module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22938_12_start : Option (Grid 12) := box22938_12_startRows.map Grid.ofRows
private theorem box22938_12_start_eq : (some (angleStart row22938Pattern row22938Cuts (208221114021707, 208590549928640))) = box22938_12_start := by decide +kernel

private def box22938_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_start.bind (run row22938Orientation.signs 5 0x76b52165738264812160))).map Grid.toRows)
private def box22938_12_gram0_run0 : Option (Grid 12) := box22938_12_gram0_run0Rows.map Grid.ofRows
private theorem box22938_12_gram0_run0_eq : (box22938_12_start.bind (run row22938Orientation.signs 5 0x76b52165738264812160)) = box22938_12_gram0_run0 := by decide +kernel

private theorem box22938_12_gram0_run : box22938_12_start.bind (run row22938Orientation.signs 5 0x76b52165738264812160) = box22938_12_gram0_run0 :=
  box22938_12_gram0_run0_eq

private def box22938_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram0_run0 0 0 4 5 (128864234569353) false).map Grid.toRows)
private def box22938_12_gram0_left : Option (Grid 12) := box22938_12_gram0_leftRows.map Grid.ofRows
private theorem box22938_12_gram0_left_eq : splitChild? row22938Orientation.signs box22938_12_gram0_run0 0 0 4 5 (128864234569353) false = box22938_12_gram0_left := by decide +kernel

private def box22938_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram0_run0 0 0 4 5 (128864234569353) true).map Grid.toRows)
private def box22938_12_gram0_right : Option (Grid 12) := box22938_12_gram0_rightRows.map Grid.ofRows
private theorem box22938_12_gram0_right_eq : splitChild? row22938Orientation.signs box22938_12_gram0_run0 0 0 4 5 (128864234569353) true = box22938_12_gram0_right := by decide +kernel

private def box22938_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram0_left.bind (run row22938Orientation.signs 15 0x635285325481954150213210853221303210923021303210435121303210))).map Grid.toRows)
private def box22938_12_gram1_run0 : Option (Grid 12) := box22938_12_gram1_run0Rows.map Grid.ofRows
private theorem box22938_12_gram1_run0_eq : (box22938_12_gram0_left.bind (run row22938Orientation.signs 15 0x635285325481954150213210853221303210923021303210435121303210)) = box22938_12_gram1_run0 := by decide +kernel

private theorem box22938_12_gram1_run : box22938_12_gram0_left.bind (run row22938Orientation.signs 15 0x635285325481954150213210853221303210923021303210435121303210) = box22938_12_gram1_run0 :=
  box22938_12_gram1_run0_eq

private def box22938_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram1_run0 0 0 4 5 (89001155814162) false).map Grid.toRows)
private def box22938_12_gram1_left : Option (Grid 12) := box22938_12_gram1_leftRows.map Grid.ofRows
private theorem box22938_12_gram1_left_eq : splitChild? row22938Orientation.signs box22938_12_gram1_run0 0 0 4 5 (89001155814162) false = box22938_12_gram1_left := by decide +kernel

private def box22938_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram1_run0 0 0 4 5 (89001155814162) true).map Grid.toRows)
private def box22938_12_gram1_right : Option (Grid 12) := box22938_12_gram1_rightRows.map Grid.ofRows
private theorem box22938_12_gram1_right_eq : splitChild? row22938Orientation.signs box22938_12_gram1_run0 0 0 4 5 (89001155814162) true = box22938_12_gram1_right := by decide +kernel

private def box22938_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram1_left.bind (run row22938Orientation.signs 32 0x958298529542983295324281534154319231954021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b394805443826052843250414031b4854285b875b865875443828451435142518541))).map Grid.toRows)
private def box22938_12_gram2_run0 : Option (Grid 12) := box22938_12_gram2_run0Rows.map Grid.ofRows
private theorem box22938_12_gram2_run0_eq : (box22938_12_gram1_left.bind (run row22938Orientation.signs 32 0x958298529542983295324281534154319231954021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b394805443826052843250414031b4854285b875b865875443828451435142518541)) = box22938_12_gram2_run0 := by decide +kernel

private def box22938_12_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram2_run0.bind (run row22938Orientation.signs 14 0x958298529542983295324281534154319231954021305310321092b6))).map Grid.toRows)
private def box22938_12_gram2_run32 : Option (Grid 12) := box22938_12_gram2_run32Rows.map Grid.ofRows
private theorem box22938_12_gram2_run32_eq : (box22938_12_gram2_run0.bind (run row22938Orientation.signs 14 0x958298529542983295324281534154319231954021305310321092b6)) = box22938_12_gram2_run32 := by decide +kernel

private theorem box22938_12_gram2_run : box22938_12_gram1_left.bind (run row22938Orientation.signs 46 0x958298529542983295324281534154319231954021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b394805443826052843250414031b4854285b875b865875443828451435142518541) = box22938_12_gram2_run32 :=
  run_from_eq row22938Orientation.signs 32 14 0x958298529542983295324281534154319231954021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b394805443826052843250414031b4854285b875b865875443828451435142518541 box22938_12_gram2_run0_eq (box22938_12_gram2_run32_eq)

def box22938_12_gram2 : Tree 12 := .close 46 0x958298529542983295324281534154319231954021305310321092b650b6b094b083b453b2539143438253415041543140312160964064204285b394805443826052843250414031b4854285b875b865875443828451435142518541
private theorem box22938_12_gram2_checked : box22938_12_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram2_run (by decide +kernel)

private def box22938_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram1_right.bind (run row22938Orientation.signs 2 0x64324251))).map Grid.toRows)
private def box22938_12_gram3_run0 : Option (Grid 12) := box22938_12_gram3_run0Rows.map Grid.ofRows
private theorem box22938_12_gram3_run0_eq : (box22938_12_gram1_right.bind (run row22938Orientation.signs 2 0x64324251)) = box22938_12_gram3_run0 := by decide +kernel

private theorem box22938_12_gram3_run : box22938_12_gram1_right.bind (run row22938Orientation.signs 2 0x64324251) = box22938_12_gram3_run0 :=
  box22938_12_gram3_run0_eq

private def box22938_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram3_run0 0 0 0 5 (169410108192389) false).map Grid.toRows)
private def box22938_12_gram3_left : Option (Grid 12) := box22938_12_gram3_leftRows.map Grid.ofRows
private theorem box22938_12_gram3_left_eq : splitChild? row22938Orientation.signs box22938_12_gram3_run0 0 0 0 5 (169410108192389) false = box22938_12_gram3_left := by decide +kernel

private def box22938_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram3_run0 0 0 0 5 (169410108192389) true).map Grid.toRows)
private def box22938_12_gram3_right : Option (Grid 12) := box22938_12_gram3_rightRows.map Grid.ofRows
private theorem box22938_12_gram3_right_eq : splitChild? row22938Orientation.signs box22938_12_gram3_run0 0 0 0 5 (169410108192389) true = box22938_12_gram3_right := by decide +kernel

private def box22938_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram3_left.bind (run row22938Orientation.signs 29 0x953232519231532121609540213053209120321092b62165b2536152605240519231502191602160964053103210615260524051502164502150))).map Grid.toRows)
private def box22938_12_gram4_run0 : Option (Grid 12) := box22938_12_gram4_run0Rows.map Grid.ofRows
private theorem box22938_12_gram4_run0_eq : (box22938_12_gram3_left.bind (run row22938Orientation.signs 29 0x953232519231532121609540213053209120321092b62165b2536152605240519231502191602160964053103210615260524051502164502150)) = box22938_12_gram4_run0 := by decide +kernel

private theorem box22938_12_gram4_run : box22938_12_gram3_left.bind (run row22938Orientation.signs 29 0x953232519231532121609540213053209120321092b62165b2536152605240519231502191602160964053103210615260524051502164502150) = box22938_12_gram4_run0 :=
  box22938_12_gram4_run0_eq

def box22938_12_gram4 : Tree 12 := .close 29 0x953232519231532121609540213053209120321092b62165b2536152605240519231502191602160964053103210615260524051502164502150
private theorem box22938_12_gram4_checked : box22938_12_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram4_run (by decide +kernel)

private def box22938_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram3_right.bind (run row22938Orientation.signs 10 0x85613210a2872130321043826152216060524051))).map Grid.toRows)
private def box22938_12_gram5_run0 : Option (Grid 12) := box22938_12_gram5_run0Rows.map Grid.ofRows
private theorem box22938_12_gram5_run0_eq : (box22938_12_gram3_right.bind (run row22938Orientation.signs 10 0x85613210a2872130321043826152216060524051)) = box22938_12_gram5_run0 := by decide +kernel

private theorem box22938_12_gram5_run : box22938_12_gram3_right.bind (run row22938Orientation.signs 10 0x85613210a2872130321043826152216060524051) = box22938_12_gram5_run0 :=
  box22938_12_gram5_run0_eq

private def box22938_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram5_run0 0 0 4 5 (108932695191757) false).map Grid.toRows)
private def box22938_12_gram5_left : Option (Grid 12) := box22938_12_gram5_leftRows.map Grid.ofRows
private theorem box22938_12_gram5_left_eq : splitChild? row22938Orientation.signs box22938_12_gram5_run0 0 0 4 5 (108932695191757) false = box22938_12_gram5_left := by decide +kernel

private def box22938_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram5_run0 0 0 4 5 (108932695191757) true).map Grid.toRows)
private def box22938_12_gram5_right : Option (Grid 12) := box22938_12_gram5_rightRows.map Grid.ofRows
private theorem box22938_12_gram5_right_eq : splitChild? row22938Orientation.signs box22938_12_gram5_run0 0 0 4 5 (108932695191757) true = box22938_12_gram5_right := by decide +kernel

private def box22938_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram5_left.bind (run row22938Orientation.signs 16 0x40b9b497b09797b574957095b0655092958298329231914092a797b585419540))).map Grid.toRows)
private def box22938_12_gram6_run0 : Option (Grid 12) := box22938_12_gram6_run0Rows.map Grid.ofRows
private theorem box22938_12_gram6_run0_eq : (box22938_12_gram5_left.bind (run row22938Orientation.signs 16 0x40b9b497b09797b574957095b0655092958298329231914092a797b585419540)) = box22938_12_gram6_run0 := by decide +kernel

private theorem box22938_12_gram6_run : box22938_12_gram5_left.bind (run row22938Orientation.signs 16 0x40b9b497b09797b574957095b0655092958298329231914092a797b585419540) = box22938_12_gram6_run0 :=
  box22938_12_gram6_run0_eq

def box22938_12_gram6 : Tree 12 := .close 16 0x40b9b497b09797b574957095b0655092958298329231914092a797b585419540
private theorem box22938_12_gram6_checked : box22938_12_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram6_run (by decide +kernel)

private def box22938_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram5_right.bind (run row22938Orientation.signs 29 0xb065b094b083b45350929582983292a797b5b395b3757392958298329541923192a797b5739591829832954192319540914092a797b540519540))).map Grid.toRows)
private def box22938_12_gram7_run0 : Option (Grid 12) := box22938_12_gram7_run0Rows.map Grid.ofRows
private theorem box22938_12_gram7_run0_eq : (box22938_12_gram5_right.bind (run row22938Orientation.signs 29 0xb065b094b083b45350929582983292a797b5b395b3757392958298329541923192a797b5739591829832954192319540914092a797b540519540)) = box22938_12_gram7_run0 := by decide +kernel

private theorem box22938_12_gram7_run : box22938_12_gram5_right.bind (run row22938Orientation.signs 29 0xb065b094b083b45350929582983292a797b5b395b3757392958298329541923192a797b5739591829832954192319540914092a797b540519540) = box22938_12_gram7_run0 :=
  box22938_12_gram7_run0_eq

def box22938_12_gram7 : Tree 12 := .close 29 0xb065b094b083b45350929582983292a797b5b395b3757392958298329541923192a797b5739591829832954192319540914092a797b540519540
private theorem box22938_12_gram7_checked : box22938_12_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box22938_12_gram7_run (by decide +kernel)

def box22938_12_gram5 : Tree 12 := .split 10 0x85613210a2872130321043826152216060524051 4 5 (108932695191757) box22938_12_gram6 box22938_12_gram7
private theorem box22938_12_gram5_checked : box22938_12_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram5_run box22938_12_gram5_left_eq box22938_12_gram5_right_eq box22938_12_gram6_checked box22938_12_gram7_checked

def box22938_12_gram3 : Tree 12 := .split 2 0x64324251 0 5 (169410108192389) box22938_12_gram4 box22938_12_gram5
private theorem box22938_12_gram3_checked : box22938_12_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram3_run box22938_12_gram3_left_eq box22938_12_gram3_right_eq box22938_12_gram4_checked box22938_12_gram5_checked

def box22938_12_gram1 : Tree 12 := .split 15 0x635285325481954150213210853221303210923021303210435121303210 4 5 (89001155814162) box22938_12_gram2 box22938_12_gram3
private theorem box22938_12_gram1_checked : box22938_12_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_12_gram1_run box22938_12_gram1_left_eq box22938_12_gram1_right_eq box22938_12_gram2_checked box22938_12_gram3_checked

private def box22938_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram0_right.bind (run row22938Orientation.signs 11 0x70828061502192302130321061522130321021303210))).map Grid.toRows)
private def box22938_12_gram8_run0 : Option (Grid 12) := box22938_12_gram8_run0Rows.map Grid.ofRows
private theorem box22938_12_gram8_run0_eq : (box22938_12_gram0_right.bind (run row22938Orientation.signs 11 0x70828061502192302130321061522130321021303210)) = box22938_12_gram8_run0 := by decide +kernel

private theorem box22938_12_gram8_run : box22938_12_gram0_right.bind (run row22938Orientation.signs 11 0x70828061502192302130321061522130321021303210) = box22938_12_gram8_run0 :=
  box22938_12_gram8_run0_eq

private def box22938_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram8_run0 0 0 4 5 (168727392248996) false).map Grid.toRows)
private def box22938_12_gram8_left : Option (Grid 12) := box22938_12_gram8_leftRows.map Grid.ofRows
private theorem box22938_12_gram8_left_eq : splitChild? row22938Orientation.signs box22938_12_gram8_run0 0 0 4 5 (168727392248996) false = box22938_12_gram8_left := by decide +kernel

private def box22938_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram8_run0 0 0 4 5 (168727392248996) true).map Grid.toRows)
private def box22938_12_gram8_right : Option (Grid 12) := box22938_12_gram8_rightRows.map Grid.ofRows
private theorem box22938_12_gram8_right_eq : splitChild? row22938Orientation.signs box22938_12_gram8_run0 0 0 4 5 (168727392248996) true = box22938_12_gram8_right := by decide +kernel

private def box22938_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram8_left.bind (run row22938Orientation.signs 2 0x40519541))).map Grid.toRows)
private def box22938_12_gram9_run0 : Option (Grid 12) := box22938_12_gram9_run0Rows.map Grid.ofRows
private theorem box22938_12_gram9_run0_eq : (box22938_12_gram8_left.bind (run row22938Orientation.signs 2 0x40519541)) = box22938_12_gram9_run0 := by decide +kernel

private theorem box22938_12_gram9_run : box22938_12_gram8_left.bind (run row22938Orientation.signs 2 0x40519541) = box22938_12_gram9_run0 :=
  box22938_12_gram9_run0_eq

private def box22938_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram9_run0 0 0 0 5 (169410108192389) false).map Grid.toRows)
private def box22938_12_gram9_left : Option (Grid 12) := box22938_12_gram9_leftRows.map Grid.ofRows
private theorem box22938_12_gram9_left_eq : splitChild? row22938Orientation.signs box22938_12_gram9_run0 0 0 0 5 (169410108192389) false = box22938_12_gram9_left := by decide +kernel

private def box22938_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram9_run0 0 0 0 5 (169410108192389) true).map Grid.toRows)
private def box22938_12_gram9_right : Option (Grid 12) := box22938_12_gram9_rightRows.map Grid.ofRows
private theorem box22938_12_gram9_right_eq : splitChild? row22938Orientation.signs box22938_12_gram9_run0 0 0 0 5 (169410108192389) true = box22938_12_gram9_right := by decide +kernel

private def box22938_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram9_left.bind (run row22938Orientation.signs 16 0xb395b36563525321954021305320321050212160213032106052405150212150))).map Grid.toRows)
private def box22938_12_gram10_run0 : Option (Grid 12) := box22938_12_gram10_run0Rows.map Grid.ofRows
private theorem box22938_12_gram10_run0_eq : (box22938_12_gram9_left.bind (run row22938Orientation.signs 16 0xb395b36563525321954021305320321050212160213032106052405150212150)) = box22938_12_gram10_run0 := by decide +kernel

private theorem box22938_12_gram10_run : box22938_12_gram9_left.bind (run row22938Orientation.signs 16 0xb395b36563525321954021305320321050212160213032106052405150212150) = box22938_12_gram10_run0 :=
  box22938_12_gram10_run0_eq

def box22938_12_gram10 : Tree 12 := .close 16 0xb395b36563525321954021305320321050212160213032106052405150212150
private theorem box22938_12_gram10_checked : box22938_12_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram10_run (by decide +kernel)

private def box22938_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram9_right.bind (run row22938Orientation.signs 9 0xa28771626152213071203210216060525310))).map Grid.toRows)
private def box22938_12_gram11_run0 : Option (Grid 12) := box22938_12_gram11_run0Rows.map Grid.ofRows
private theorem box22938_12_gram11_run0_eq : (box22938_12_gram9_right.bind (run row22938Orientation.signs 9 0xa28771626152213071203210216060525310)) = box22938_12_gram11_run0 := by decide +kernel

private theorem box22938_12_gram11_run : box22938_12_gram9_right.bind (run row22938Orientation.signs 9 0xa28771626152213071203210216060525310) = box22938_12_gram11_run0 :=
  box22938_12_gram11_run0_eq

private def box22938_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram11_run0 0 0 4 5 (148795813409174) false).map Grid.toRows)
private def box22938_12_gram11_left : Option (Grid 12) := box22938_12_gram11_leftRows.map Grid.ofRows
private theorem box22938_12_gram11_left_eq : splitChild? row22938Orientation.signs box22938_12_gram11_run0 0 0 4 5 (148795813409174) false = box22938_12_gram11_left := by decide +kernel

private def box22938_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram11_run0 0 0 4 5 (148795813409174) true).map Grid.toRows)
private def box22938_12_gram11_right : Option (Grid 12) := box22938_12_gram11_rightRows.map Grid.ofRows
private theorem box22938_12_gram11_right_eq : splitChild? row22938Orientation.signs box22938_12_gram11_run0 0 0 4 5 (148795813409174) true = box22938_12_gram11_right := by decide +kernel

private def box22938_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram11_left.bind (run row22938Orientation.signs 12 0x5092952092a797b595419540924091409253425140519540))).map Grid.toRows)
private def box22938_12_gram12_run0 : Option (Grid 12) := box22938_12_gram12_run0Rows.map Grid.ofRows
private theorem box22938_12_gram12_run0_eq : (box22938_12_gram11_left.bind (run row22938Orientation.signs 12 0x5092952092a797b595419540924091409253425140519540)) = box22938_12_gram12_run0 := by decide +kernel

private theorem box22938_12_gram12_run : box22938_12_gram11_left.bind (run row22938Orientation.signs 12 0x5092952092a797b595419540924091409253425140519540) = box22938_12_gram12_run0 :=
  box22938_12_gram12_run0_eq

def box22938_12_gram12 : Tree 12 := .close 12 0x5092952092a797b595419540924091409253425140519540
private theorem box22938_12_gram12_checked : box22938_12_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram12_run (by decide +kernel)

private def box22938_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram11_right.bind (run row22938Orientation.signs 3 0x439064514051))).map Grid.toRows)
private def box22938_12_gram13_run0 : Option (Grid 12) := box22938_12_gram13_run0Rows.map Grid.ofRows
private theorem box22938_12_gram13_run0_eq : (box22938_12_gram11_right.bind (run row22938Orientation.signs 3 0x439064514051)) = box22938_12_gram13_run0 := by decide +kernel

private theorem box22938_12_gram13_run : box22938_12_gram11_right.bind (run row22938Orientation.signs 3 0x439064514051) = box22938_12_gram13_run0 :=
  box22938_12_gram13_run0_eq

private def box22938_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram13_run0 0 0 0 5 (189000329060514) false).map Grid.toRows)
private def box22938_12_gram13_left : Option (Grid 12) := box22938_12_gram13_leftRows.map Grid.ofRows
private theorem box22938_12_gram13_left_eq : splitChild? row22938Orientation.signs box22938_12_gram13_run0 0 0 0 5 (189000329060514) false = box22938_12_gram13_left := by decide +kernel

private def box22938_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram13_run0 0 0 0 5 (189000329060514) true).map Grid.toRows)
private def box22938_12_gram13_right : Option (Grid 12) := box22938_12_gram13_rightRows.map Grid.ofRows
private theorem box22938_12_gram13_right_eq : splitChild? row22938Orientation.signs box22938_12_gram13_run0 0 0 0 5 (189000329060514) true = box22938_12_gram13_right := by decide +kernel

private def box22938_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram13_left.bind (run row22938Orientation.signs 28 0x90b6b07670957692967296527681954192312160964021309520321092a797b5b06591436052435140519541923143509150215095405310))).map Grid.toRows)
private def box22938_12_gram14_run0 : Option (Grid 12) := box22938_12_gram14_run0Rows.map Grid.ofRows
private theorem box22938_12_gram14_run0_eq : (box22938_12_gram13_left.bind (run row22938Orientation.signs 28 0x90b6b07670957692967296527681954192312160964021309520321092a797b5b06591436052435140519541923143509150215095405310)) = box22938_12_gram14_run0 := by decide +kernel

private theorem box22938_12_gram14_run : box22938_12_gram13_left.bind (run row22938Orientation.signs 28 0x90b6b07670957692967296527681954192312160964021309520321092a797b5b06591436052435140519541923143509150215095405310) = box22938_12_gram14_run0 :=
  box22938_12_gram14_run0_eq

def box22938_12_gram14 : Tree 12 := .close 28 0x90b6b07670957692967296527681954192312160964021309520321092a797b5b06591436052435140519541923143509150215095405310
private theorem box22938_12_gram14_checked : box22938_12_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram14_run (by decide +kernel)

private def box22938_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram13_right.bind (run row22938Orientation.signs 12 0x9351952092a797b595439143904343519541915095405310))).map Grid.toRows)
private def box22938_12_gram15_run0 : Option (Grid 12) := box22938_12_gram15_run0Rows.map Grid.ofRows
private theorem box22938_12_gram15_run0_eq : (box22938_12_gram13_right.bind (run row22938Orientation.signs 12 0x9351952092a797b595439143904343519541915095405310)) = box22938_12_gram15_run0 := by decide +kernel

private theorem box22938_12_gram15_run : box22938_12_gram13_right.bind (run row22938Orientation.signs 12 0x9351952092a797b595439143904343519541915095405310) = box22938_12_gram15_run0 :=
  box22938_12_gram15_run0_eq

def box22938_12_gram15 : Tree 12 := .close 12 0x9351952092a797b595439143904343519541915095405310
private theorem box22938_12_gram15_checked : box22938_12_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box22938_12_gram15_run (by decide +kernel)

def box22938_12_gram13 : Tree 12 := .split 3 0x439064514051 0 5 (189000329060514) box22938_12_gram14 box22938_12_gram15
private theorem box22938_12_gram13_checked : box22938_12_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram13_run box22938_12_gram13_left_eq box22938_12_gram13_right_eq box22938_12_gram14_checked box22938_12_gram15_checked

def box22938_12_gram11 : Tree 12 := .split 9 0xa28771626152213071203210216060525310 4 5 (148795813409174) box22938_12_gram12 box22938_12_gram13
private theorem box22938_12_gram11_checked : box22938_12_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram11_run box22938_12_gram11_left_eq box22938_12_gram11_right_eq box22938_12_gram12_checked box22938_12_gram13_checked

def box22938_12_gram9 : Tree 12 := .split 2 0x40519541 0 5 (169410108192389) box22938_12_gram10 box22938_12_gram11
private theorem box22938_12_gram9_checked : box22938_12_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box22938_12_gram9_run box22938_12_gram9_left_eq box22938_12_gram9_right_eq box22938_12_gram10_checked box22938_12_gram11_checked

private def box22938_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram8_right.bind (run row22938Orientation.signs 2 0x64514251))).map Grid.toRows)
private def box22938_12_gram16_run0 : Option (Grid 12) := box22938_12_gram16_run0Rows.map Grid.ofRows
private theorem box22938_12_gram16_run0_eq : (box22938_12_gram8_right.bind (run row22938Orientation.signs 2 0x64514251)) = box22938_12_gram16_run0 := by decide +kernel

private theorem box22938_12_gram16_run : box22938_12_gram8_right.bind (run row22938Orientation.signs 2 0x64514251) = box22938_12_gram16_run0 :=
  box22938_12_gram16_run0_eq

private def box22938_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram16_run0 0 0 0 5 (169410108192389) false).map Grid.toRows)
private def box22938_12_gram16_left : Option (Grid 12) := box22938_12_gram16_leftRows.map Grid.ofRows
private theorem box22938_12_gram16_left_eq : splitChild? row22938Orientation.signs box22938_12_gram16_run0 0 0 0 5 (169410108192389) false = box22938_12_gram16_left := by decide +kernel

private def box22938_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram16_run0 0 0 0 5 (169410108192389) true).map Grid.toRows)
private def box22938_12_gram16_right : Option (Grid 12) := box22938_12_gram16_rightRows.map Grid.ofRows
private theorem box22938_12_gram16_right_eq : splitChild? row22938Orientation.signs box22938_12_gram16_run0 0 0 0 5 (169410108192389) true = box22938_12_gram16_right := by decide +kernel

private def box22938_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram16_left.bind (run row22938Orientation.signs 32 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321502121602130532061206310321092b62165b253b162615260529632923150214260916021609640213063103210b1652165b253615260524051502121505310))).map Grid.toRows)
private def box22938_12_gram17_run0 : Option (Grid 12) := box22938_12_gram17_run0Rows.map Grid.ofRows
private theorem box22938_12_gram17_run0_eq : (box22938_12_gram16_left.bind (run row22938Orientation.signs 32 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321502121602130532061206310321092b62165b253b162615260529632923150214260916021609640213063103210b1652165b253615260524051502121505310)) = box22938_12_gram17_run0 := by decide +kernel

private def box22938_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram17_run0.bind (run row22938Orientation.signs 22 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321))).map Grid.toRows)
private def box22938_12_gram17_run32 : Option (Grid 12) := box22938_12_gram17_run32Rows.map Grid.ofRows
private theorem box22938_12_gram17_run32_eq : (box22938_12_gram17_run0.bind (run row22938Orientation.signs 22 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321)) = box22938_12_gram17_run32 := by decide +kernel

private theorem box22938_12_gram17_run : box22938_12_gram16_left.bind (run row22938Orientation.signs 54 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321502121602130532061206310321092b62165b253b162615260529632923150214260916021609640213063103210b1652165b253615260524051502121505310) = box22938_12_gram17_run32 :=
  run_from_eq row22938Orientation.signs 32 22 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321502121602130532061206310321092b62165b253b162615260529632923150214260916021609640213063103210b1652165b253615260524051502121505310 box22938_12_gram17_run0_eq (box22938_12_gram17_run32_eq)

def box22938_12_gram17 : Tree 12 := .close 54 0xb095b065b593b083b86380539543b89263526052983295328532b8618561b361826180613251923153214321502121602130532061206310321092b62165b253b162615260529632923150214260916021609640213063103210b1652165b253615260524051502121505310
private theorem box22938_12_gram17_checked : box22938_12_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram17_run (by decide +kernel)

private def box22938_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram16_right.bind (run row22938Orientation.signs 13 0x4321425343214382425142312130321043902160605240515310))).map Grid.toRows)
private def box22938_12_gram18_run0 : Option (Grid 12) := box22938_12_gram18_run0Rows.map Grid.ofRows
private theorem box22938_12_gram18_run0_eq : (box22938_12_gram16_right.bind (run row22938Orientation.signs 13 0x4321425343214382425142312130321043902160605240515310)) = box22938_12_gram18_run0 := by decide +kernel

private theorem box22938_12_gram18_run : box22938_12_gram16_right.bind (run row22938Orientation.signs 13 0x4321425343214382425142312130321043902160605240515310) = box22938_12_gram18_run0 :=
  box22938_12_gram18_run0_eq

private def box22938_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram18_run0 0 0 4 5 (188658971088818) false).map Grid.toRows)
private def box22938_12_gram18_left : Option (Grid 12) := box22938_12_gram18_leftRows.map Grid.ofRows
private theorem box22938_12_gram18_left_eq : splitChild? row22938Orientation.signs box22938_12_gram18_run0 0 0 4 5 (188658971088818) false = box22938_12_gram18_left := by decide +kernel

private def box22938_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram18_run0 0 0 4 5 (188658971088818) true).map Grid.toRows)
private def box22938_12_gram18_right : Option (Grid 12) := box22938_12_gram18_rightRows.map Grid.ofRows
private theorem box22938_12_gram18_right_eq : splitChild? row22938Orientation.signs box22938_12_gram18_run0 0 0 4 5 (188658971088818) true = box22938_12_gram18_right := by decide +kernel

private def box22938_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram18_left.bind (run row22938Orientation.signs 2 0x91434351))).map Grid.toRows)
private def box22938_12_gram19_run0 : Option (Grid 12) := box22938_12_gram19_run0Rows.map Grid.ofRows
private theorem box22938_12_gram19_run0_eq : (box22938_12_gram18_left.bind (run row22938Orientation.signs 2 0x91434351)) = box22938_12_gram19_run0 := by decide +kernel

private theorem box22938_12_gram19_run : box22938_12_gram18_left.bind (run row22938Orientation.signs 2 0x91434351) = box22938_12_gram19_run0 :=
  box22938_12_gram19_run0_eq

private def box22938_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram19_run0 0 0 0 5 (189000329060514) false).map Grid.toRows)
private def box22938_12_gram19_left : Option (Grid 12) := box22938_12_gram19_leftRows.map Grid.ofRows
private theorem box22938_12_gram19_left_eq : splitChild? row22938Orientation.signs box22938_12_gram19_run0 0 0 0 5 (189000329060514) false = box22938_12_gram19_left := by decide +kernel

private def box22938_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_12_gram19_run0 0 0 0 5 (189000329060514) true).map Grid.toRows)
private def box22938_12_gram19_right : Option (Grid 12) := box22938_12_gram19_rightRows.map Grid.ofRows
private theorem box22938_12_gram19_right_eq : splitChild? row22938Orientation.signs box22938_12_gram19_run0 0 0 0 5 (189000329060514) true = box22938_12_gram19_right := by decide +kernel

private def box22938_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram19_left.bind (run row22938Orientation.signs 32 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b1626152983296329132813282619231964021306310321092b6b365b25390436152963281328261645192319640213063103210b3652165615243902160213063103210b165615260524351405121505310))).map Grid.toRows)
private def box22938_12_gram20_run0 : Option (Grid 12) := box22938_12_gram20_run0Rows.map Grid.ofRows
private theorem box22938_12_gram20_run0_eq : (box22938_12_gram19_left.bind (run row22938Orientation.signs 32 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b1626152983296329132813282619231964021306310321092b6b365b25390436152963281328261645192319640213063103210b3652165615243902160213063103210b165615260524351405121505310)) = box22938_12_gram20_run0 := by decide +kernel

private def box22938_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram20_run0.bind (run row22938Orientation.signs 25 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b16261529832963291328132826192319640))).map Grid.toRows)
private def box22938_12_gram20_run32 : Option (Grid 12) := box22938_12_gram20_run32Rows.map Grid.ofRows
private theorem box22938_12_gram20_run32_eq : (box22938_12_gram20_run0.bind (run row22938Orientation.signs 25 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b16261529832963291328132826192319640)) = box22938_12_gram20_run32 := by decide +kernel

private theorem box22938_12_gram20_run : box22938_12_gram19_left.bind (run row22938Orientation.signs 57 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b1626152983296329132813282619231964021306310321092b6b365b25390436152963281328261645192319640213063103210b3652165615243902160213063103210b165615260524351405121505310) = box22938_12_gram20_run32 :=
  run_from_eq row22938Orientation.signs 32 25 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b1626152983296329132813282619231964021306310321092b6b365b25390436152963281328261645192319640213063103210b3652165615243902160213063103210b165615260524351405121505310 box22938_12_gram20_run0_eq (box22938_12_gram20_run32_eq)

def box22938_12_gram20 : Tree 12 := .close 57 0x98b5b895b892983295328532b86185618261954192312130321092b6b896b253b1626152983296329132813282619231964021306310321092b6b365b25390436152963281328261645192319640213063103210b3652165615243902160213063103210b165615260524351405121505310
private theorem box22938_12_gram20_checked : box22938_12_gram20.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box22938_12_gram20_run (by decide +kernel)

private def box22938_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram19_right.bind (run row22938Orientation.signs 14 0x30b6b395b095b0655094409395439043635260524351953195305310))).map Grid.toRows)
private def box22938_12_gram21_run0 : Option (Grid 12) := box22938_12_gram21_run0Rows.map Grid.ofRows
private theorem box22938_12_gram21_run0_eq : (box22938_12_gram19_right.bind (run row22938Orientation.signs 14 0x30b6b395b095b0655094409395439043635260524351953195305310)) = box22938_12_gram21_run0 := by decide +kernel

private theorem box22938_12_gram21_run : box22938_12_gram19_right.bind (run row22938Orientation.signs 14 0x30b6b395b095b0655094409395439043635260524351953195305310) = box22938_12_gram21_run0 :=
  box22938_12_gram21_run0_eq

def box22938_12_gram21 : Tree 12 := .close 14 0x30b6b395b095b0655094409395439043635260524351953195305310
private theorem box22938_12_gram21_checked : box22938_12_gram21.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box22938_12_gram21_run (by decide +kernel)

def box22938_12_gram19 : Tree 12 := .split 2 0x91434351 0 5 (189000329060514) box22938_12_gram20 box22938_12_gram21
private theorem box22938_12_gram19_checked : box22938_12_gram19.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box22938_12_gram19_run box22938_12_gram19_left_eq box22938_12_gram19_right_eq box22938_12_gram20_checked box22938_12_gram21_checked

private def box22938_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_12_gram18_right.bind (run row22938Orientation.signs 14 0x94304310409390439041403143904310914340314390431043514051))).map Grid.toRows)
private def box22938_12_gram22_run0 : Option (Grid 12) := box22938_12_gram22_run0Rows.map Grid.ofRows
private theorem box22938_12_gram22_run0_eq : (box22938_12_gram18_right.bind (run row22938Orientation.signs 14 0x94304310409390439041403143904310914340314390431043514051)) = box22938_12_gram22_run0 := by decide +kernel

private theorem box22938_12_gram22_run : box22938_12_gram18_right.bind (run row22938Orientation.signs 14 0x94304310409390439041403143904310914340314390431043514051) = box22938_12_gram22_run0 :=
  box22938_12_gram22_run0_eq

def box22938_12_gram22 : Tree 12 := .close 14 0x94304310409390439041403143904310914340314390431043514051
private theorem box22938_12_gram22_checked : box22938_12_gram22.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box22938_12_gram22_run (by decide +kernel)

def box22938_12_gram18 : Tree 12 := .split 13 0x4321425343214382425142312130321043902160605240515310 4 5 (188658971088818) box22938_12_gram19 box22938_12_gram22
private theorem box22938_12_gram18_checked : box22938_12_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram18_run box22938_12_gram18_left_eq box22938_12_gram18_right_eq box22938_12_gram19_checked box22938_12_gram22_checked

def box22938_12_gram16 : Tree 12 := .split 2 0x64514251 0 5 (169410108192389) box22938_12_gram17 box22938_12_gram18
private theorem box22938_12_gram16_checked : box22938_12_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram16_run box22938_12_gram16_left_eq box22938_12_gram16_right_eq box22938_12_gram17_checked box22938_12_gram18_checked

def box22938_12_gram8 : Tree 12 := .split 11 0x70828061502192302130321061522130321021303210 4 5 (168727392248996) box22938_12_gram9 box22938_12_gram16
private theorem box22938_12_gram8_checked : box22938_12_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_12_gram8_run box22938_12_gram8_left_eq box22938_12_gram8_right_eq box22938_12_gram9_checked box22938_12_gram16_checked

def box22938_12_gram0 : Tree 12 := .split 5 0x76b52165738264812160 4 5 (128864234569353) box22938_12_gram1 box22938_12_gram8
private theorem box22938_12_gram0_checked : box22938_12_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_12_start = true :=
  Tree.checkToFrom_split_eq box22938_12_gram0_run box22938_12_gram0_left_eq box22938_12_gram0_right_eq box22938_12_gram1_checked box22938_12_gram8_checked

def box22938_12 : CoherenceTree 12 := .box box22938_12_gram0

theorem box22938_12_checked : box22938_12.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22938_12_gram0)
    box22938_12_start_eq box22938_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
