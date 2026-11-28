module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22938_11_start : Option (Grid 12) := box22938_11_startRows.map Grid.ofRows
private theorem box22938_11_start_eq : (some (angleStart row22938Pattern row22938Cuts (207851678114774, 208221114021707))) = box22938_11_start := by decide +kernel

private def box22938_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_start.bind (run row22938Orientation.signs 3 0x76b564812160))).map Grid.toRows)
private def box22938_11_gram0_run0 : Option (Grid 12) := box22938_11_gram0_run0Rows.map Grid.ofRows
private theorem box22938_11_gram0_run0_eq : (box22938_11_start.bind (run row22938Orientation.signs 3 0x76b564812160)) = box22938_11_gram0_run0 := by decide +kernel

private theorem box22938_11_gram0_run : box22938_11_start.bind (run row22938Orientation.signs 3 0x76b564812160) = box22938_11_gram0_run0 :=
  box22938_11_gram0_run0_eq

private def box22938_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram0_run0 0 0 4 5 (127816492416487) false).map Grid.toRows)
private def box22938_11_gram0_left : Option (Grid 12) := box22938_11_gram0_leftRows.map Grid.ofRows
private theorem box22938_11_gram0_left_eq : splitChild? row22938Orientation.signs box22938_11_gram0_run0 0 0 4 5 (127816492416487) false = box22938_11_gram0_left := by decide +kernel

private def box22938_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram0_run0 0 0 4 5 (127816492416487) true).map Grid.toRows)
private def box22938_11_gram0_right : Option (Grid 12) := box22938_11_gram0_rightRows.map Grid.ofRows
private theorem box22938_11_gram0_right_eq : splitChild? row22938Orientation.signs box22938_11_gram0_run0 0 0 4 5 (127816492416487) true = box22938_11_gram0_right := by decide +kernel

private def box22938_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram0_left.bind (run row22938Orientation.signs 16 0x321063528532548195415021923021303210853221303210a287435121303210))).map Grid.toRows)
private def box22938_11_gram1_run0 : Option (Grid 12) := box22938_11_gram1_run0Rows.map Grid.ofRows
private theorem box22938_11_gram1_run0_eq : (box22938_11_gram0_left.bind (run row22938Orientation.signs 16 0x321063528532548195415021923021303210853221303210a287435121303210)) = box22938_11_gram1_run0 := by decide +kernel

private theorem box22938_11_gram1_run : box22938_11_gram0_left.bind (run row22938Orientation.signs 16 0x321063528532548195415021923021303210853221303210a287435121303210) = box22938_11_gram1_run0 :=
  box22938_11_gram1_run0_eq

private def box22938_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram1_run0 0 0 4 5 (87614251382489) false).map Grid.toRows)
private def box22938_11_gram1_left : Option (Grid 12) := box22938_11_gram1_leftRows.map Grid.ofRows
private theorem box22938_11_gram1_left_eq : splitChild? row22938Orientation.signs box22938_11_gram1_run0 0 0 4 5 (87614251382489) false = box22938_11_gram1_left := by decide +kernel

private def box22938_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram1_run0 0 0 4 5 (87614251382489) true).map Grid.toRows)
private def box22938_11_gram1_right : Option (Grid 12) := box22938_11_gram1_rightRows.map Grid.ofRows
private theorem box22938_11_gram1_right_eq : splitChild? row22938Orientation.signs box22938_11_gram1_run0 0 0 4 5 (87614251382489) true = box22938_11_gram1_right := by decide +kernel

private def box22938_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram1_left.bind (run row22938Orientation.signs 32 0x985295429832953242815431923121509540914021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b39443826052843250414031b4854285b875b8658754438280528451435142518541))).map Grid.toRows)
private def box22938_11_gram2_run0 : Option (Grid 12) := box22938_11_gram2_run0Rows.map Grid.ofRows
private theorem box22938_11_gram2_run0_eq : (box22938_11_gram1_left.bind (run row22938Orientation.signs 32 0x985295429832953242815431923121509540914021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b39443826052843250414031b4854285b875b8658754438280528451435142518541)) = box22938_11_gram2_run0 := by decide +kernel

private def box22938_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram2_run0.bind (run row22938Orientation.signs 14 0x985295429832953242815431923121509540914021305310321092b6))).map Grid.toRows)
private def box22938_11_gram2_run32 : Option (Grid 12) := box22938_11_gram2_run32Rows.map Grid.ofRows
private theorem box22938_11_gram2_run32_eq : (box22938_11_gram2_run0.bind (run row22938Orientation.signs 14 0x985295429832953242815431923121509540914021305310321092b6)) = box22938_11_gram2_run32 := by decide +kernel

private theorem box22938_11_gram2_run : box22938_11_gram1_left.bind (run row22938Orientation.signs 46 0x985295429832953242815431923121509540914021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b39443826052843250414031b4854285b875b8658754438280528451435142518541) = box22938_11_gram2_run32 :=
  run_from_eq row22938Orientation.signs 32 14 0x985295429832953242815431923121509540914021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b39443826052843250414031b4854285b875b8658754438280528451435142518541 box22938_11_gram2_run0_eq (box22938_11_gram2_run32_eq)

def box22938_11_gram2 : Tree 12 := .close 46 0x985295429832953242815431923121509540914021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b39443826052843250414031b4854285b875b8658754438280528451435142518541
private theorem box22938_11_gram2_checked : box22938_11_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram2_run (by decide +kernel)

private def box22938_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram1_right.bind (run row22938Orientation.signs 2 0x64324251))).map Grid.toRows)
private def box22938_11_gram3_run0 : Option (Grid 12) := box22938_11_gram3_run0Rows.map Grid.ofRows
private theorem box22938_11_gram3_run0_eq : (box22938_11_gram1_right.bind (run row22938Orientation.signs 2 0x64324251)) = box22938_11_gram3_run0 := by decide +kernel

private theorem box22938_11_gram3_run : box22938_11_gram1_right.bind (run row22938Orientation.signs 2 0x64324251) = box22938_11_gram3_run0 :=
  box22938_11_gram3_run0_eq

private def box22938_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram3_run0 0 0 0 5 (168878802228340) false).map Grid.toRows)
private def box22938_11_gram3_left : Option (Grid 12) := box22938_11_gram3_leftRows.map Grid.ofRows
private theorem box22938_11_gram3_left_eq : splitChild? row22938Orientation.signs box22938_11_gram3_run0 0 0 0 5 (168878802228340) false = box22938_11_gram3_left := by decide +kernel

private def box22938_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram3_run0 0 0 0 5 (168878802228340) true).map Grid.toRows)
private def box22938_11_gram3_right : Option (Grid 12) := box22938_11_gram3_rightRows.map Grid.ofRows
private theorem box22938_11_gram3_right_eq : splitChild? row22938Orientation.signs box22938_11_gram3_run0 0 0 0 5 (168878802228340) true = box22938_11_gram3_right := by decide +kernel

private def box22938_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram3_left.bind (run row22938Orientation.signs 24 0x9532923153212160954021305320321092b62165b2536152605240515021916021609640531032106152605264502150))).map Grid.toRows)
private def box22938_11_gram4_run0 : Option (Grid 12) := box22938_11_gram4_run0Rows.map Grid.ofRows
private theorem box22938_11_gram4_run0_eq : (box22938_11_gram3_left.bind (run row22938Orientation.signs 24 0x9532923153212160954021305320321092b62165b2536152605240515021916021609640531032106152605264502150)) = box22938_11_gram4_run0 := by decide +kernel

private theorem box22938_11_gram4_run : box22938_11_gram3_left.bind (run row22938Orientation.signs 24 0x9532923153212160954021305320321092b62165b2536152605240515021916021609640531032106152605264502150) = box22938_11_gram4_run0 :=
  box22938_11_gram4_run0_eq

def box22938_11_gram4 : Tree 12 := .close 24 0x9532923153212160954021305320321092b62165b2536152605240515021916021609640531032106152605264502150
private theorem box22938_11_gram4_checked : box22938_11_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram4_run (by decide +kernel)

private def box22938_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram3_right.bind (run row22938Orientation.signs 32 0x5092952092a797b59582983292a797b59582983292a797b595829231918298329231984032108032856180612130321061522130321092a797b521609540914060524051))).map Grid.toRows)
private def box22938_11_gram5_run0 : Option (Grid 12) := box22938_11_gram5_run0Rows.map Grid.ofRows
private theorem box22938_11_gram5_run0_eq : (box22938_11_gram3_right.bind (run row22938Orientation.signs 32 0x5092952092a797b59582983292a797b59582983292a797b595829231918298329231984032108032856180612130321061522130321092a797b521609540914060524051)) = box22938_11_gram5_run0 := by decide +kernel

private def box22938_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram5_run0.bind (run row22938Orientation.signs 2 0x50929520))).map Grid.toRows)
private def box22938_11_gram5_run32 : Option (Grid 12) := box22938_11_gram5_run32Rows.map Grid.ofRows
private theorem box22938_11_gram5_run32_eq : (box22938_11_gram5_run0.bind (run row22938Orientation.signs 2 0x50929520)) = box22938_11_gram5_run32 := by decide +kernel

private theorem box22938_11_gram5_run : box22938_11_gram3_right.bind (run row22938Orientation.signs 34 0x5092952092a797b59582983292a797b59582983292a797b595829231918298329231984032108032856180612130321061522130321092a797b521609540914060524051) = box22938_11_gram5_run32 :=
  run_from_eq row22938Orientation.signs 32 2 0x5092952092a797b59582983292a797b59582983292a797b595829231918298329231984032108032856180612130321061522130321092a797b521609540914060524051 box22938_11_gram5_run0_eq (box22938_11_gram5_run32_eq)

def box22938_11_gram5 : Tree 12 := .close 34 0x5092952092a797b59582983292a797b59582983292a797b595829231918298329231984032108032856180612130321061522130321092a797b521609540914060524051
private theorem box22938_11_gram5_checked : box22938_11_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_11_gram5_run (by decide +kernel)

def box22938_11_gram3 : Tree 12 := .split 2 0x64324251 0 5 (168878802228340) box22938_11_gram4 box22938_11_gram5
private theorem box22938_11_gram3_checked : box22938_11_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_11_gram3_run box22938_11_gram3_left_eq box22938_11_gram3_right_eq box22938_11_gram4_checked box22938_11_gram5_checked

def box22938_11_gram1 : Tree 12 := .split 16 0x321063528532548195415021923021303210853221303210a287435121303210 4 5 (87614251382489) box22938_11_gram2 box22938_11_gram3
private theorem box22938_11_gram1_checked : box22938_11_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_11_gram1_run box22938_11_gram1_left_eq box22938_11_gram1_right_eq box22938_11_gram2_checked box22938_11_gram3_checked

private def box22938_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram0_right.bind (run row22938Orientation.signs 14 0x70828061502192302130321061522130321021303210645121303210))).map Grid.toRows)
private def box22938_11_gram6_run0 : Option (Grid 12) := box22938_11_gram6_run0Rows.map Grid.ofRows
private theorem box22938_11_gram6_run0_eq : (box22938_11_gram0_right.bind (run row22938Orientation.signs 14 0x70828061502192302130321061522130321021303210645121303210)) = box22938_11_gram6_run0 := by decide +kernel

private theorem box22938_11_gram6_run : box22938_11_gram0_right.bind (run row22938Orientation.signs 14 0x70828061502192302130321061522130321021303210645121303210) = box22938_11_gram6_run0 :=
  box22938_11_gram6_run0_eq

private def box22938_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram6_run0 0 0 4 5 (168018803219097) false).map Grid.toRows)
private def box22938_11_gram6_left : Option (Grid 12) := box22938_11_gram6_leftRows.map Grid.ofRows
private theorem box22938_11_gram6_left_eq : splitChild? row22938Orientation.signs box22938_11_gram6_run0 0 0 4 5 (168018803219097) false = box22938_11_gram6_left := by decide +kernel

private def box22938_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram6_run0 0 0 4 5 (168018803219097) true).map Grid.toRows)
private def box22938_11_gram6_right : Option (Grid 12) := box22938_11_gram6_rightRows.map Grid.ofRows
private theorem box22938_11_gram6_right_eq : splitChild? row22938Orientation.signs box22938_11_gram6_run0 0 0 4 5 (168018803219097) true = box22938_11_gram6_right := by decide +kernel

private def box22938_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram6_left.bind (run row22938Orientation.signs 3 0x914043104051))).map Grid.toRows)
private def box22938_11_gram7_run0 : Option (Grid 12) := box22938_11_gram7_run0Rows.map Grid.ofRows
private theorem box22938_11_gram7_run0_eq : (box22938_11_gram6_left.bind (run row22938Orientation.signs 3 0x914043104051)) = box22938_11_gram7_run0 := by decide +kernel

private theorem box22938_11_gram7_run : box22938_11_gram6_left.bind (run row22938Orientation.signs 3 0x914043104051) = box22938_11_gram7_run0 :=
  box22938_11_gram7_run0_eq

private def box22938_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram7_run0 0 0 0 5 (168878802228340) false).map Grid.toRows)
private def box22938_11_gram7_left : Option (Grid 12) := box22938_11_gram7_leftRows.map Grid.ofRows
private theorem box22938_11_gram7_left_eq : splitChild? row22938Orientation.signs box22938_11_gram7_run0 0 0 0 5 (168878802228340) false = box22938_11_gram7_left := by decide +kernel

private def box22938_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram7_run0 0 0 0 5 (168878802228340) true).map Grid.toRows)
private def box22938_11_gram7_right : Option (Grid 12) := box22938_11_gram7_rightRows.map Grid.ofRows
private theorem box22938_11_gram7_right_eq : splitChild? row22938Orientation.signs box22938_11_gram7_run0 0 0 0 5 (168878802228340) true = box22938_11_gram7_right := by decide +kernel

private def box22938_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram7_left.bind (run row22938Orientation.signs 32 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130532061206310321092b62165b253b1626152605280328261502121609640914021306420532061203210b1652165b25361526052425140515021215095405310))).map Grid.toRows)
private def box22938_11_gram8_run0 : Option (Grid 12) := box22938_11_gram8_run0Rows.map Grid.ofRows
private theorem box22938_11_gram8_run0_eq : (box22938_11_gram7_left.bind (run row22938Orientation.signs 32 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130532061206310321092b62165b253b1626152605280328261502121609640914021306420532061203210b1652165b25361526052425140515021215095405310)) = box22938_11_gram8_run0 := by decide +kernel

private def box22938_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram8_run0.bind (run row22938Orientation.signs 22 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130))).map Grid.toRows)
private def box22938_11_gram8_run32 : Option (Grid 12) := box22938_11_gram8_run32Rows.map Grid.ofRows
private theorem box22938_11_gram8_run32_eq : (box22938_11_gram8_run0.bind (run row22938Orientation.signs 22 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130)) = box22938_11_gram8_run32 := by decide +kernel

private theorem box22938_11_gram8_run : box22938_11_gram7_left.bind (run row22938Orientation.signs 54 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130532061206310321092b62165b253b1626152605280328261502121609640914021306420532061203210b1652165b25361526052425140515021215095405310) = box22938_11_gram8_run32 :=
  run_from_eq row22938Orientation.signs 32 22 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130532061206310321092b62165b253b1626152605280328261502121609640914021306420532061203210b1652165b25361526052425140515021215095405310 box22938_11_gram8_run0_eq (box22938_11_gram8_run32_eq)

def box22938_11_gram8 : Tree 12 := .close 54 0xb095b065b593b083b8638053b8926352983295328032b8618561b36182613251923153215021816021602130532061206310321092b62165b253b1626152605280328261502121609640914021306420532061203210b1652165b25361526052425140515021215095405310
private theorem box22938_11_gram8_checked : box22938_11_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram8_run (by decide +kernel)

private def box22938_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram7_right.bind (run row22938Orientation.signs 9 0xa28771626152213071203210216060525310))).map Grid.toRows)
private def box22938_11_gram9_run0 : Option (Grid 12) := box22938_11_gram9_run0Rows.map Grid.ofRows
private theorem box22938_11_gram9_run0_eq : (box22938_11_gram7_right.bind (run row22938Orientation.signs 9 0xa28771626152213071203210216060525310)) = box22938_11_gram9_run0 := by decide +kernel

private theorem box22938_11_gram9_run : box22938_11_gram7_right.bind (run row22938Orientation.signs 9 0xa28771626152213071203210216060525310) = box22938_11_gram9_run0 :=
  box22938_11_gram9_run0_eq

private def box22938_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram9_run0 0 0 4 5 (147917647817792) false).map Grid.toRows)
private def box22938_11_gram9_left : Option (Grid 12) := box22938_11_gram9_leftRows.map Grid.ofRows
private theorem box22938_11_gram9_left_eq : splitChild? row22938Orientation.signs box22938_11_gram9_run0 0 0 4 5 (147917647817792) false = box22938_11_gram9_left := by decide +kernel

private def box22938_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram9_run0 0 0 4 5 (147917647817792) true).map Grid.toRows)
private def box22938_11_gram9_right : Option (Grid 12) := box22938_11_gram9_rightRows.map Grid.ofRows
private theorem box22938_11_gram9_right_eq : splitChild? row22938Orientation.signs box22938_11_gram9_run0 0 0 4 5 (147917647817792) true = box22938_11_gram9_right := by decide +kernel

private def box22938_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram9_left.bind (run row22938Orientation.signs 17 0x952092a797b59532954195409240914092a797b59253425343514251405195419540))).map Grid.toRows)
private def box22938_11_gram10_run0 : Option (Grid 12) := box22938_11_gram10_run0Rows.map Grid.ofRows
private theorem box22938_11_gram10_run0_eq : (box22938_11_gram9_left.bind (run row22938Orientation.signs 17 0x952092a797b59532954195409240914092a797b59253425343514251405195419540)) = box22938_11_gram10_run0 := by decide +kernel

private theorem box22938_11_gram10_run : box22938_11_gram9_left.bind (run row22938Orientation.signs 17 0x952092a797b59532954195409240914092a797b59253425343514251405195419540) = box22938_11_gram10_run0 :=
  box22938_11_gram10_run0_eq

def box22938_11_gram10 : Tree 12 := .close 17 0x952092a797b59532954195409240914092a797b59253425343514251405195419540
private theorem box22938_11_gram10_checked : box22938_11_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram10_run (by decide +kernel)

private def box22938_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram9_right.bind (run row22938Orientation.signs 3 0x645140519541))).map Grid.toRows)
private def box22938_11_gram11_run0 : Option (Grid 12) := box22938_11_gram11_run0Rows.map Grid.ofRows
private theorem box22938_11_gram11_run0_eq : (box22938_11_gram9_right.bind (run row22938Orientation.signs 3 0x645140519541)) = box22938_11_gram11_run0 := by decide +kernel

private theorem box22938_11_gram11_run : box22938_11_gram9_right.bind (run row22938Orientation.signs 3 0x645140519541) = box22938_11_gram11_run0 :=
  box22938_11_gram11_run0_eq

private def box22938_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram11_run0 0 0 0 5 (188549958125023) false).map Grid.toRows)
private def box22938_11_gram11_left : Option (Grid 12) := box22938_11_gram11_leftRows.map Grid.ofRows
private theorem box22938_11_gram11_left_eq : splitChild? row22938Orientation.signs box22938_11_gram11_run0 0 0 0 5 (188549958125023) false = box22938_11_gram11_left := by decide +kernel

private def box22938_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram11_run0 0 0 0 5 (188549958125023) true).map Grid.toRows)
private def box22938_11_gram11_right : Option (Grid 12) := box22938_11_gram11_rightRows.map Grid.ofRows
private theorem box22938_11_gram11_right_eq : splitChild? row22938Orientation.signs box22938_11_gram11_run0 0 0 0 5 (188549958125023) true = box22938_11_gram11_right := by decide +kernel

private def box22938_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram11_left.bind (run row22938Orientation.signs 20 0x90b6b0767095b0657692967276819231216096402130321092a797b5605240519541915021509540))).map Grid.toRows)
private def box22938_11_gram12_run0 : Option (Grid 12) := box22938_11_gram12_run0Rows.map Grid.ofRows
private theorem box22938_11_gram12_run0_eq : (box22938_11_gram11_left.bind (run row22938Orientation.signs 20 0x90b6b0767095b0657692967276819231216096402130321092a797b5605240519541915021509540)) = box22938_11_gram12_run0 := by decide +kernel

private theorem box22938_11_gram12_run : box22938_11_gram11_left.bind (run row22938Orientation.signs 20 0x90b6b0767095b0657692967276819231216096402130321092a797b5605240519541915021509540) = box22938_11_gram12_run0 :=
  box22938_11_gram12_run0_eq

def box22938_11_gram12 : Tree 12 := .close 20 0x90b6b0767095b0657692967276819231216096402130321092a797b5605240519541915021509540
private theorem box22938_11_gram12_checked : box22938_11_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram12_run (by decide +kernel)

private def box22938_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram11_right.bind (run row22938Orientation.signs 21 0x642164b0b49042909240b43092a797b5b395b075b0654253954390434351405195419150215095405310))).map Grid.toRows)
private def box22938_11_gram13_run0 : Option (Grid 12) := box22938_11_gram13_run0Rows.map Grid.ofRows
private theorem box22938_11_gram13_run0_eq : (box22938_11_gram11_right.bind (run row22938Orientation.signs 21 0x642164b0b49042909240b43092a797b5b395b075b0654253954390434351405195419150215095405310)) = box22938_11_gram13_run0 := by decide +kernel

private theorem box22938_11_gram13_run : box22938_11_gram11_right.bind (run row22938Orientation.signs 21 0x642164b0b49042909240b43092a797b5b395b075b0654253954390434351405195419150215095405310) = box22938_11_gram13_run0 :=
  box22938_11_gram13_run0_eq

def box22938_11_gram13 : Tree 12 := .close 21 0x642164b0b49042909240b43092a797b5b395b075b0654253954390434351405195419150215095405310
private theorem box22938_11_gram13_checked : box22938_11_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box22938_11_gram13_run (by decide +kernel)

def box22938_11_gram11 : Tree 12 := .split 3 0x645140519541 0 5 (188549958125023) box22938_11_gram12 box22938_11_gram13
private theorem box22938_11_gram11_checked : box22938_11_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box22938_11_gram11_run box22938_11_gram11_left_eq box22938_11_gram11_right_eq box22938_11_gram12_checked box22938_11_gram13_checked

def box22938_11_gram9 : Tree 12 := .split 9 0xa28771626152213071203210216060525310 4 5 (147917647817792) box22938_11_gram10 box22938_11_gram11
private theorem box22938_11_gram9_checked : box22938_11_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box22938_11_gram9_run box22938_11_gram9_left_eq box22938_11_gram9_right_eq box22938_11_gram10_checked box22938_11_gram11_checked

def box22938_11_gram7 : Tree 12 := .split 3 0x914043104051 0 5 (168878802228340) box22938_11_gram8 box22938_11_gram9
private theorem box22938_11_gram7_checked : box22938_11_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box22938_11_gram7_run box22938_11_gram7_left_eq box22938_11_gram7_right_eq box22938_11_gram8_checked box22938_11_gram9_checked

private def box22938_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram6_right.bind (run row22938Orientation.signs 2 0x64514251))).map Grid.toRows)
private def box22938_11_gram14_run0 : Option (Grid 12) := box22938_11_gram14_run0Rows.map Grid.ofRows
private theorem box22938_11_gram14_run0_eq : (box22938_11_gram6_right.bind (run row22938Orientation.signs 2 0x64514251)) = box22938_11_gram14_run0 := by decide +kernel

private theorem box22938_11_gram14_run : box22938_11_gram6_right.bind (run row22938Orientation.signs 2 0x64514251) = box22938_11_gram14_run0 :=
  box22938_11_gram14_run0_eq

private def box22938_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram14_run0 0 0 0 5 (168878802228340) false).map Grid.toRows)
private def box22938_11_gram14_left : Option (Grid 12) := box22938_11_gram14_leftRows.map Grid.ofRows
private theorem box22938_11_gram14_left_eq : splitChild? row22938Orientation.signs box22938_11_gram14_run0 0 0 0 5 (168878802228340) false = box22938_11_gram14_left := by decide +kernel

private def box22938_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram14_run0 0 0 0 5 (168878802228340) true).map Grid.toRows)
private def box22938_11_gram14_right : Option (Grid 12) := box22938_11_gram14_rightRows.map Grid.ofRows
private theorem box22938_11_gram14_right_eq : splitChild? row22938Orientation.signs box22938_11_gram14_run0 0 0 0 5 (168878802228340) true = box22938_11_gram14_right := by decide +kernel

private def box22938_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram14_left.bind (run row22938Orientation.signs 32 0xb865b593b8929832953285328561b3618261325195419231532121602130532061206310321092b62165b253b1626152605296328132923150219160216096402130631053103210b165b253615260524051502121505310))).map Grid.toRows)
private def box22938_11_gram15_run0 : Option (Grid 12) := box22938_11_gram15_run0Rows.map Grid.ofRows
private theorem box22938_11_gram15_run0_eq : (box22938_11_gram14_left.bind (run row22938Orientation.signs 32 0xb865b593b8929832953285328561b3618261325195419231532121602130532061206310321092b62165b253b1626152605296328132923150219160216096402130631053103210b165b253615260524051502121505310)) = box22938_11_gram15_run0 := by decide +kernel

private def box22938_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram15_run0.bind (run row22938Orientation.signs 12 0xb865b593b8929832953285328561b3618261325195419231))).map Grid.toRows)
private def box22938_11_gram15_run32 : Option (Grid 12) := box22938_11_gram15_run32Rows.map Grid.ofRows
private theorem box22938_11_gram15_run32_eq : (box22938_11_gram15_run0.bind (run row22938Orientation.signs 12 0xb865b593b8929832953285328561b3618261325195419231)) = box22938_11_gram15_run32 := by decide +kernel

private theorem box22938_11_gram15_run : box22938_11_gram14_left.bind (run row22938Orientation.signs 44 0xb865b593b8929832953285328561b3618261325195419231532121602130532061206310321092b62165b253b1626152605296328132923150219160216096402130631053103210b165b253615260524051502121505310) = box22938_11_gram15_run32 :=
  run_from_eq row22938Orientation.signs 32 12 0xb865b593b8929832953285328561b3618261325195419231532121602130532061206310321092b62165b253b1626152605296328132923150219160216096402130631053103210b165b253615260524051502121505310 box22938_11_gram15_run0_eq (box22938_11_gram15_run32_eq)

def box22938_11_gram15 : Tree 12 := .close 44 0xb865b593b8929832953285328561b3618261325195419231532121602130532061206310321092b62165b253b1626152605296328132923150219160216096402130631053103210b165b253615260524051502121505310
private theorem box22938_11_gram15_checked : box22938_11_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram15_run (by decide +kernel)

private def box22938_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram14_right.bind (run row22938Orientation.signs 15 0x432142534321213032104382425142312130321043902160605240515310))).map Grid.toRows)
private def box22938_11_gram16_run0 : Option (Grid 12) := box22938_11_gram16_run0Rows.map Grid.ofRows
private theorem box22938_11_gram16_run0_eq : (box22938_11_gram14_right.bind (run row22938Orientation.signs 15 0x432142534321213032104382425142312130321043902160605240515310)) = box22938_11_gram16_run0 := by decide +kernel

private theorem box22938_11_gram16_run : box22938_11_gram14_right.bind (run row22938Orientation.signs 15 0x432142534321213032104382425142312130321043902160605240515310) = box22938_11_gram16_run0 :=
  box22938_11_gram16_run0_eq

private def box22938_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram16_run0 0 0 4 5 (188119958620402) false).map Grid.toRows)
private def box22938_11_gram16_left : Option (Grid 12) := box22938_11_gram16_leftRows.map Grid.ofRows
private theorem box22938_11_gram16_left_eq : splitChild? row22938Orientation.signs box22938_11_gram16_run0 0 0 4 5 (188119958620402) false = box22938_11_gram16_left := by decide +kernel

private def box22938_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram16_run0 0 0 4 5 (188119958620402) true).map Grid.toRows)
private def box22938_11_gram16_right : Option (Grid 12) := box22938_11_gram16_rightRows.map Grid.ofRows
private theorem box22938_11_gram16_right_eq : splitChild? row22938Orientation.signs box22938_11_gram16_run0 0 0 4 5 (188119958620402) true = box22938_11_gram16_right := by decide +kernel

private def box22938_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram16_left.bind (run row22938Orientation.signs 2 0x91434351))).map Grid.toRows)
private def box22938_11_gram17_run0 : Option (Grid 12) := box22938_11_gram17_run0Rows.map Grid.ofRows
private theorem box22938_11_gram17_run0_eq : (box22938_11_gram16_left.bind (run row22938Orientation.signs 2 0x91434351)) = box22938_11_gram17_run0 := by decide +kernel

private theorem box22938_11_gram17_run : box22938_11_gram16_left.bind (run row22938Orientation.signs 2 0x91434351) = box22938_11_gram17_run0 :=
  box22938_11_gram17_run0_eq

private def box22938_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram17_run0 0 0 0 5 (188549958125023) false).map Grid.toRows)
private def box22938_11_gram17_left : Option (Grid 12) := box22938_11_gram17_leftRows.map Grid.ofRows
private theorem box22938_11_gram17_left_eq : splitChild? row22938Orientation.signs box22938_11_gram17_run0 0 0 0 5 (188549958125023) false = box22938_11_gram17_left := by decide +kernel

private def box22938_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_11_gram17_run0 0 0 0 5 (188549958125023) true).map Grid.toRows)
private def box22938_11_gram17_right : Option (Grid 12) := box22938_11_gram17_rightRows.map Grid.ofRows
private theorem box22938_11_gram17_right_eq : splitChild? row22938Orientation.signs box22938_11_gram17_run0 0 0 0 5 (188549958125023) true = box22938_11_gram17_right := by decide +kernel

private def box22938_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram17_left.bind (run row22938Orientation.signs 16 0xb094b460b430b395b075708280619541b0659143615260524351405121505310))).map Grid.toRows)
private def box22938_11_gram18_run0 : Option (Grid 12) := box22938_11_gram18_run0Rows.map Grid.ofRows
private theorem box22938_11_gram18_run0_eq : (box22938_11_gram17_left.bind (run row22938Orientation.signs 16 0xb094b460b430b395b075708280619541b0659143615260524351405121505310)) = box22938_11_gram18_run0 := by decide +kernel

private theorem box22938_11_gram18_run : box22938_11_gram17_left.bind (run row22938Orientation.signs 16 0xb094b460b430b395b075708280619541b0659143615260524351405121505310) = box22938_11_gram18_run0 :=
  box22938_11_gram18_run0_eq

def box22938_11_gram18 : Tree 12 := .close 16 0xb094b460b430b395b075708280619541b0659143615260524351405121505310
private theorem box22938_11_gram18_checked : box22938_11_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box22938_11_gram18_run (by decide +kernel)

private def box22938_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram17_right.bind (run row22938Orientation.signs 12 0x30b6b395b095b06595439043635260524351953195305310))).map Grid.toRows)
private def box22938_11_gram19_run0 : Option (Grid 12) := box22938_11_gram19_run0Rows.map Grid.ofRows
private theorem box22938_11_gram19_run0_eq : (box22938_11_gram17_right.bind (run row22938Orientation.signs 12 0x30b6b395b095b06595439043635260524351953195305310)) = box22938_11_gram19_run0 := by decide +kernel

private theorem box22938_11_gram19_run : box22938_11_gram17_right.bind (run row22938Orientation.signs 12 0x30b6b395b095b06595439043635260524351953195305310) = box22938_11_gram19_run0 :=
  box22938_11_gram19_run0_eq

def box22938_11_gram19 : Tree 12 := .close 12 0x30b6b395b095b06595439043635260524351953195305310
private theorem box22938_11_gram19_checked : box22938_11_gram19.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box22938_11_gram19_run (by decide +kernel)

def box22938_11_gram17 : Tree 12 := .split 2 0x91434351 0 5 (188549958125023) box22938_11_gram18 box22938_11_gram19
private theorem box22938_11_gram17_checked : box22938_11_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box22938_11_gram17_run box22938_11_gram17_left_eq box22938_11_gram17_right_eq box22938_11_gram18_checked box22938_11_gram19_checked

private def box22938_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_11_gram16_right.bind (run row22938Orientation.signs 15 0x943043104093904390414031439043109143904340314390431043514051))).map Grid.toRows)
private def box22938_11_gram20_run0 : Option (Grid 12) := box22938_11_gram20_run0Rows.map Grid.ofRows
private theorem box22938_11_gram20_run0_eq : (box22938_11_gram16_right.bind (run row22938Orientation.signs 15 0x943043104093904390414031439043109143904340314390431043514051)) = box22938_11_gram20_run0 := by decide +kernel

private theorem box22938_11_gram20_run : box22938_11_gram16_right.bind (run row22938Orientation.signs 15 0x943043104093904390414031439043109143904340314390431043514051) = box22938_11_gram20_run0 :=
  box22938_11_gram20_run0_eq

def box22938_11_gram20 : Tree 12 := .close 15 0x943043104093904390414031439043109143904340314390431043514051
private theorem box22938_11_gram20_checked : box22938_11_gram20.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box22938_11_gram20_run (by decide +kernel)

def box22938_11_gram16 : Tree 12 := .split 15 0x432142534321213032104382425142312130321043902160605240515310 4 5 (188119958620402) box22938_11_gram17 box22938_11_gram20
private theorem box22938_11_gram16_checked : box22938_11_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box22938_11_gram16_run box22938_11_gram16_left_eq box22938_11_gram16_right_eq box22938_11_gram17_checked box22938_11_gram20_checked

def box22938_11_gram14 : Tree 12 := .split 2 0x64514251 0 5 (168878802228340) box22938_11_gram15 box22938_11_gram16
private theorem box22938_11_gram14_checked : box22938_11_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_11_gram14_run box22938_11_gram14_left_eq box22938_11_gram14_right_eq box22938_11_gram15_checked box22938_11_gram16_checked

def box22938_11_gram6 : Tree 12 := .split 14 0x70828061502192302130321061522130321021303210645121303210 4 5 (168018803219097) box22938_11_gram7 box22938_11_gram14
private theorem box22938_11_gram6_checked : box22938_11_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_11_gram6_run box22938_11_gram6_left_eq box22938_11_gram6_right_eq box22938_11_gram7_checked box22938_11_gram14_checked

def box22938_11_gram0 : Tree 12 := .split 3 0x76b564812160 4 5 (127816492416487) box22938_11_gram1 box22938_11_gram6
private theorem box22938_11_gram0_checked : box22938_11_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_11_start = true :=
  Tree.checkToFrom_split_eq box22938_11_gram0_run box22938_11_gram0_left_eq box22938_11_gram0_right_eq box22938_11_gram1_checked box22938_11_gram6_checked

def box22938_11 : CoherenceTree 12 := .box box22938_11_gram0

theorem box22938_11_checked : box22938_11.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22938_11_gram0)
    box22938_11_start_eq box22938_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
