module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box30.Bounds

/-! # Gram checks for row 23860 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_30_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram230_right.bind (run row23860Orientation.signs 3 0x654054b1b281))).map Grid.toRows)
private def box23860_30_gram282_run0 : Option (Grid 12) := box23860_30_gram282_run0Rows.map Grid.ofRows
private theorem box23860_30_gram282_run0_eq : (box23860_30_gram230_right.bind (run row23860Orientation.signs 3 0x654054b1b281)) = box23860_30_gram282_run0 := by decide +kernel

private theorem box23860_30_gram282_run : box23860_30_gram230_right.bind (run row23860Orientation.signs 3 0x654054b1b281) = box23860_30_gram282_run0 :=
  box23860_30_gram282_run0_eq

private def box23860_30_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram282_run0 0 0 0 5 (168668646866084) false).map Grid.toRows)
private def box23860_30_gram282_left : Option (Grid 12) := box23860_30_gram282_leftRows.map Grid.ofRows
private theorem box23860_30_gram282_left_eq : splitChild? row23860Orientation.signs box23860_30_gram282_run0 0 0 0 5 (168668646866084) false = box23860_30_gram282_left := by decide +kernel

private def box23860_30_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram282_run0 0 0 0 5 (168668646866084) true).map Grid.toRows)
private def box23860_30_gram282_right : Option (Grid 12) := box23860_30_gram282_rightRows.map Grid.ofRows
private theorem box23860_30_gram282_right_eq : splitChild? row23860Orientation.signs box23860_30_gram282_run0 0 0 0 5 (168668646866084) true = box23860_30_gram282_right := by decide +kernel

private def box23860_30_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram282_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310))).map Grid.toRows)
private def box23860_30_gram283_run0 : Option (Grid 12) := box23860_30_gram283_run0Rows.map Grid.ofRows
private theorem box23860_30_gram283_run0_eq : (box23860_30_gram282_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310)) = box23860_30_gram283_run0 := by decide +kernel

private theorem box23860_30_gram283_run : box23860_30_gram282_left.bind (run row23860Orientation.signs 7 0x521021b6b2536152b35121505310) = box23860_30_gram283_run0 :=
  box23860_30_gram283_run0_eq

def box23860_30_gram283 : Tree 12 := .close 7 0x521021b6b2536152b35121505310
private theorem box23860_30_gram283_checked : box23860_30_gram283.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram282_left = true :=
  Tree.checkToFrom_close_eq box23860_30_gram283_run (by decide +kernel)

private def box23860_30_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram282_right.bind (run row23860Orientation.signs 32 0x61b5b253215365b2b062706260527681213071203210b253215365b2706286b17681b26021307120321061b5215365b2b06286b12130321061b5b253215321303210215321303210215332102130321081b32153b351b0515310))).map Grid.toRows)
private def box23860_30_gram284_run0 : Option (Grid 12) := box23860_30_gram284_run0Rows.map Grid.ofRows
private theorem box23860_30_gram284_run0_eq : (box23860_30_gram282_right.bind (run row23860Orientation.signs 32 0x61b5b253215365b2b062706260527681213071203210b253215365b2706286b17681b26021307120321061b5215365b2b06286b12130321061b5b253215321303210215321303210215332102130321081b32153b351b0515310)) = box23860_30_gram284_run0 := by decide +kernel

private def box23860_30_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram284_run0.bind (run row23860Orientation.signs 13 0x61b5b253215365b2b062706260527681213071203210b2532153))).map Grid.toRows)
private def box23860_30_gram284_run32 : Option (Grid 12) := box23860_30_gram284_run32Rows.map Grid.ofRows
private theorem box23860_30_gram284_run32_eq : (box23860_30_gram284_run0.bind (run row23860Orientation.signs 13 0x61b5b253215365b2b062706260527681213071203210b2532153)) = box23860_30_gram284_run32 := by decide +kernel

private theorem box23860_30_gram284_run : box23860_30_gram282_right.bind (run row23860Orientation.signs 45 0x61b5b253215365b2b062706260527681213071203210b253215365b2706286b17681b26021307120321061b5215365b2b06286b12130321061b5b253215321303210215321303210215332102130321081b32153b351b0515310) = box23860_30_gram284_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x61b5b253215365b2b062706260527681213071203210b253215365b2706286b17681b26021307120321061b5215365b2b06286b12130321061b5b253215321303210215321303210215332102130321081b32153b351b0515310 box23860_30_gram284_run0_eq (box23860_30_gram284_run32_eq)

private def box23860_30_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram284_run32 0 0 1 11 (178735293807916) false).map Grid.toRows)
private def box23860_30_gram284_left : Option (Grid 12) := box23860_30_gram284_leftRows.map Grid.ofRows
private theorem box23860_30_gram284_left_eq : splitChild? row23860Orientation.signs box23860_30_gram284_run32 0 0 1 11 (178735293807916) false = box23860_30_gram284_left := by decide +kernel

private def box23860_30_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_30_gram284_run32 0 0 1 11 (178735293807916) true).map Grid.toRows)
private def box23860_30_gram284_right : Option (Grid 12) := box23860_30_gram284_rightRows.map Grid.ofRows
private theorem box23860_30_gram284_right_eq : splitChild? row23860Orientation.signs box23860_30_gram284_run32 0 0 1 11 (178735293807916) true = box23860_30_gram284_right := by decide +kernel

private def box23860_30_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram284_left.bind (run row23860Orientation.signs 32 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b842b561b521b581b3b253215365b27062605286b1b7817681b261b3514351405153417120321021b661b5b253215365b2706286b154b143b17681b26071203210))).map Grid.toRows)
private def box23860_30_gram285_run0 : Option (Grid 12) := box23860_30_gram285_run0Rows.map Grid.ofRows
private theorem box23860_30_gram285_run0_eq : (box23860_30_gram284_left.bind (run row23860Orientation.signs 32 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b842b561b521b581b3b253215365b27062605286b1b7817681b261b3514351405153417120321021b661b5b253215365b2706286b154b143b17681b26071203210)) = box23860_30_gram285_run0 := by decide +kernel

private def box23860_30_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram285_run0.bind (run row23860Orientation.signs 32 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b8))).map Grid.toRows)
private def box23860_30_gram285_run32 : Option (Grid 12) := box23860_30_gram285_run32Rows.map Grid.ofRows
private theorem box23860_30_gram285_run32_eq : (box23860_30_gram285_run0.bind (run row23860Orientation.signs 32 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b8)) = box23860_30_gram285_run32 := by decide +kernel

private def box23860_30_gram285_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram285_run32.bind (run row23860Orientation.signs 32 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b781))).map Grid.toRows)
private def box23860_30_gram285_run64 : Option (Grid 12) := box23860_30_gram285_run64Rows.map Grid.ofRows
private theorem box23860_30_gram285_run64_eq : (box23860_30_gram285_run32.bind (run row23860Orientation.signs 32 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b781)) = box23860_30_gram285_run64 := by decide +kernel

private def box23860_30_gram285_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram285_run64.bind (run row23860Orientation.signs 9 0x52b662b5b25365b2b261b321532121b06120))).map Grid.toRows)
private def box23860_30_gram285_run96 : Option (Grid 12) := box23860_30_gram285_run96Rows.map Grid.ofRows
private theorem box23860_30_gram285_run96_eq : (box23860_30_gram285_run64.bind (run row23860Orientation.signs 9 0x52b662b5b25365b2b261b321532121b06120)) = box23860_30_gram285_run96 := by decide +kernel

private theorem box23860_30_gram285_run : box23860_30_gram284_left.bind (run row23860Orientation.signs 105 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b842b561b521b581b3b253215365b27062605286b1b7817681b261b3514351405153417120321021b661b5b253215365b2706286b154b143b17681b26071203210) = box23860_30_gram285_run96 :=
  run_from_eq row23860Orientation.signs 32 73 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b842b561b521b581b3b253215365b27062605286b1b7817681b261b3514351405153417120321021b661b5b253215365b2706286b154b143b17681b26071203210 box23860_30_gram285_run0_eq (run_from_eq row23860Orientation.signs 32 41 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b8 box23860_30_gram285_run32_eq (run_from_eq row23860Orientation.signs 32 9 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b781 box23860_30_gram285_run64_eq (box23860_30_gram285_run96_eq)))

def box23860_30_gram285 : Tree 12 := .close 105 0x52b662b5b25365b2b261b321532121b0612061b881b621b661b5b25365b2b06286b18671b261b0615341b321432121b042607160321076b861b881b621b6718661b5b253215365b2b0627062604286b1b78176818671b261b061534142314031b3214321426071603210718661b521b581b3b253215365b27062604286b176818671b26142314031b32142607160321076b842b561b521b581b3b253215365b27062605286b1b7817681b261b3514351405153417120321021b661b5b253215365b2706286b154b143b17681b26071203210
private theorem box23860_30_gram285_checked : box23860_30_gram285.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram284_left = true :=
  Tree.checkToFrom_close_eq box23860_30_gram285_run (by decide +kernel)

private def box23860_30_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_30_gram284_right.bind (run row23860Orientation.signs 1 0xb031))).map Grid.toRows)
private def box23860_30_gram286_run0 : Option (Grid 12) := box23860_30_gram286_run0Rows.map Grid.ofRows
private theorem box23860_30_gram286_run0_eq : (box23860_30_gram284_right.bind (run row23860Orientation.signs 1 0xb031)) = box23860_30_gram286_run0 := by decide +kernel

private theorem box23860_30_gram286_run : box23860_30_gram284_right.bind (run row23860Orientation.signs 1 0xb031) = box23860_30_gram286_run0 :=
  box23860_30_gram286_run0_eq

def box23860_30_gram286 : Tree 12 := .close 1 0xb031
private theorem box23860_30_gram286_checked : box23860_30_gram286.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram284_right = true :=
  Tree.checkToFrom_close_eq box23860_30_gram286_run (by decide +kernel)

def box23860_30_gram284 : Tree 12 := .split 45 0x61b5b253215365b2b062706260527681213071203210b253215365b2706286b17681b26021307120321061b5215365b2b06286b12130321061b5b253215321303210215321303210215332102130321081b32153b351b0515310 1 11 (178735293807916) box23860_30_gram285 box23860_30_gram286
private theorem box23860_30_gram284_checked : box23860_30_gram284.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram282_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram284_run box23860_30_gram284_left_eq box23860_30_gram284_right_eq box23860_30_gram285_checked box23860_30_gram286_checked

def box23860_30_gram282 : Tree 12 := .split 3 0x654054b1b281 0 5 (168668646866084) box23860_30_gram283 box23860_30_gram284
theorem box23860_30_gram282_checked : box23860_30_gram282.checkToFrom row23860Orientation.signs (fun _ => false) box23860_30_gram230_right = true :=
  Tree.checkToFrom_split_eq box23860_30_gram282_run box23860_30_gram282_left_eq box23860_30_gram282_right_eq box23860_30_gram283_checked box23860_30_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
