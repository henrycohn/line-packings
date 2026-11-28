module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box9517_8_start : Option (Grid 12) := box9517_8_startRows.map Grid.ofRows
private theorem box9517_8_start_eq : (some (angleStart row9517Pattern row9517Cuts (206743370393976, 207112806300908))) = box9517_8_start := by decide +kernel

private def box9517_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_start.bind (run row9517Orientation.signs 27 0x40314380431040314380431040314380431040314380431040314380431040314380431032104031438021404310a8b785b750424021))).map Grid.toRows)
private def box9517_8_gram0_run0 : Option (Grid 12) := box9517_8_gram0_run0Rows.map Grid.ofRows
private theorem box9517_8_gram0_run0_eq : (box9517_8_start.bind (run row9517Orientation.signs 27 0x40314380431040314380431040314380431040314380431040314380431040314380431032104031438021404310a8b785b750424021)) = box9517_8_gram0_run0 := by decide +kernel

private theorem box9517_8_gram0_run : box9517_8_start.bind (run row9517Orientation.signs 27 0x40314380431040314380431040314380431040314380431040314380431040314380431032104031438021404310a8b785b750424021) = box9517_8_gram0_run0 :=
  box9517_8_gram0_run0_eq

private def box9517_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram0_run0 0 0 5 6 (114671920349500) false).map Grid.toRows)
private def box9517_8_gram0_left : Option (Grid 12) := box9517_8_gram0_leftRows.map Grid.ofRows
private theorem box9517_8_gram0_left_eq : splitChild? row9517Orientation.signs box9517_8_gram0_run0 0 0 5 6 (114671920349500) false = box9517_8_gram0_left := by decide +kernel

private def box9517_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram0_run0 0 0 5 6 (114671920349500) true).map Grid.toRows)
private def box9517_8_gram0_right : Option (Grid 12) := box9517_8_gram0_rightRows.map Grid.ofRows
private theorem box9517_8_gram0_right_eq : splitChild? row9517Orientation.signs box9517_8_gram0_run0 0 0 5 6 (114671920349500) true = box9517_8_gram0_right := by decide +kernel

private def box9517_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram0_left.bind (run row9517Orientation.signs 5 0x40314310403143804310))).map Grid.toRows)
private def box9517_8_gram1_run0 : Option (Grid 12) := box9517_8_gram1_run0Rows.map Grid.ofRows
private theorem box9517_8_gram1_run0_eq : (box9517_8_gram0_left.bind (run row9517Orientation.signs 5 0x40314310403143804310)) = box9517_8_gram1_run0 := by decide +kernel

private theorem box9517_8_gram1_run : box9517_8_gram0_left.bind (run row9517Orientation.signs 5 0x40314310403143804310) = box9517_8_gram1_run0 :=
  box9517_8_gram1_run0_eq

private def box9517_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram1_run0 0 0 6 9 (-116833522949415) false).map Grid.toRows)
private def box9517_8_gram1_left : Option (Grid 12) := box9517_8_gram1_leftRows.map Grid.ofRows
private theorem box9517_8_gram1_left_eq : splitChild? row9517Orientation.signs box9517_8_gram1_run0 0 0 6 9 (-116833522949415) false = box9517_8_gram1_left := by decide +kernel

private def box9517_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram1_run0 0 0 6 9 (-116833522949415) true).map Grid.toRows)
private def box9517_8_gram1_right : Option (Grid 12) := box9517_8_gram1_rightRows.map Grid.ofRows
private theorem box9517_8_gram1_right_eq : splitChild? row9517Orientation.signs box9517_8_gram1_run0 0 0 6 9 (-116833522949415) true = box9517_8_gram1_right := by decide +kernel

private def box9517_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram1_left.bind (run row9517Orientation.signs 5 0x97a575baba75608486b9))).map Grid.toRows)
private def box9517_8_gram2_run0 : Option (Grid 12) := box9517_8_gram2_run0Rows.map Grid.ofRows
private theorem box9517_8_gram2_run0_eq : (box9517_8_gram1_left.bind (run row9517Orientation.signs 5 0x97a575baba75608486b9)) = box9517_8_gram2_run0 := by decide +kernel

private theorem box9517_8_gram2_run : box9517_8_gram1_left.bind (run row9517Orientation.signs 5 0x97a575baba75608486b9) = box9517_8_gram2_run0 :=
  box9517_8_gram2_run0_eq

private def box9517_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram2_run0 0 0 5 6 (68451477373796) false).map Grid.toRows)
private def box9517_8_gram2_left : Option (Grid 12) := box9517_8_gram2_leftRows.map Grid.ofRows
private theorem box9517_8_gram2_left_eq : splitChild? row9517Orientation.signs box9517_8_gram2_run0 0 0 5 6 (68451477373796) false = box9517_8_gram2_left := by decide +kernel

private def box9517_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram2_run0 0 0 5 6 (68451477373796) true).map Grid.toRows)
private def box9517_8_gram2_right : Option (Grid 12) := box9517_8_gram2_rightRows.map Grid.ofRows
private theorem box9517_8_gram2_right_eq : splitChild? row9517Orientation.signs box9517_8_gram2_run0 0 0 5 6 (68451477373796) true = box9517_8_gram2_right := by decide +kernel

private def box9517_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram2_left.bind (run row9517Orientation.signs 24 0x8730872082b972b980b970b990b8b09890b7b9a597a57083ba92b062904275a982b69765b2659265726587b365b2b265))).map Grid.toRows)
private def box9517_8_gram3_run0 : Option (Grid 12) := box9517_8_gram3_run0Rows.map Grid.ofRows
private theorem box9517_8_gram3_run0_eq : (box9517_8_gram2_left.bind (run row9517Orientation.signs 24 0x8730872082b972b980b970b990b8b09890b7b9a597a57083ba92b062904275a982b69765b2659265726587b365b2b265)) = box9517_8_gram3_run0 := by decide +kernel

private theorem box9517_8_gram3_run : box9517_8_gram2_left.bind (run row9517Orientation.signs 24 0x8730872082b972b980b970b990b8b09890b7b9a597a57083ba92b062904275a982b69765b2659265726587b365b2b265) = box9517_8_gram3_run0 :=
  box9517_8_gram3_run0_eq

def box9517_8_gram3 : Tree 12 := .close 24 0x8730872082b972b980b970b990b8b09890b7b9a597a57083ba92b062904275a982b69765b2659265726587b365b2b265
private theorem box9517_8_gram3_checked : box9517_8_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_8_gram3_run (by decide +kernel)

private def box9517_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram2_right.bind (run row9517Orientation.signs 30 0x421040b8b4977496217697a5b975967572656194b092b0629042904192ba72b975a965979276917672b597a5ba75967575a997a575a997657465b265))).map Grid.toRows)
private def box9517_8_gram4_run0 : Option (Grid 12) := box9517_8_gram4_run0Rows.map Grid.ofRows
private theorem box9517_8_gram4_run0_eq : (box9517_8_gram2_right.bind (run row9517Orientation.signs 30 0x421040b8b4977496217697a5b975967572656194b092b0629042904192ba72b975a965979276917672b597a5ba75967575a997a575a997657465b265)) = box9517_8_gram4_run0 := by decide +kernel

private theorem box9517_8_gram4_run : box9517_8_gram2_right.bind (run row9517Orientation.signs 30 0x421040b8b4977496217697a5b975967572656194b092b0629042904192ba72b975a965979276917672b597a5ba75967575a997a575a997657465b265) = box9517_8_gram4_run0 :=
  box9517_8_gram4_run0_eq

def box9517_8_gram4 : Tree 12 := .close 30 0x421040b8b4977496217697a5b975967572656194b092b0629042904192ba72b975a965979276917672b597a5ba75967575a997a575a997657465b265
private theorem box9517_8_gram4_checked : box9517_8_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram4_run (by decide +kernel)

def box9517_8_gram2 : Tree 12 := .split 5 0x97a575baba75608486b9 5 6 (68451477373796) box9517_8_gram3 box9517_8_gram4
private theorem box9517_8_gram2_checked : box9517_8_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram2_run box9517_8_gram2_left_eq box9517_8_gram2_right_eq box9517_8_gram3_checked box9517_8_gram4_checked

private def box9517_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram1_right.bind (run row9517Orientation.signs 9 0x824121306084324043108694403143804310))).map Grid.toRows)
private def box9517_8_gram5_run0 : Option (Grid 12) := box9517_8_gram5_run0Rows.map Grid.ofRows
private theorem box9517_8_gram5_run0_eq : (box9517_8_gram1_right.bind (run row9517Orientation.signs 9 0x824121306084324043108694403143804310)) = box9517_8_gram5_run0 := by decide +kernel

private theorem box9517_8_gram5_run : box9517_8_gram1_right.bind (run row9517Orientation.signs 9 0x824121306084324043108694403143804310) = box9517_8_gram5_run0 :=
  box9517_8_gram5_run0_eq

private def box9517_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram5_run0 0 0 5 6 (68451477373796) false).map Grid.toRows)
private def box9517_8_gram5_left : Option (Grid 12) := box9517_8_gram5_leftRows.map Grid.ofRows
private theorem box9517_8_gram5_left_eq : splitChild? row9517Orientation.signs box9517_8_gram5_run0 0 0 5 6 (68451477373796) false = box9517_8_gram5_left := by decide +kernel

private def box9517_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram5_run0 0 0 5 6 (68451477373796) true).map Grid.toRows)
private def box9517_8_gram5_right : Option (Grid 12) := box9517_8_gram5_rightRows.map Grid.ofRows
private theorem box9517_8_gram5_right_eq : splitChild? row9517Orientation.signs box9517_8_gram5_run0 0 0 5 6 (68451477373796) true = box9517_8_gram5_right := by decide +kernel

private def box9517_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram5_left.bind (run row9517Orientation.signs 21 0xb26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b265))).map Grid.toRows)
private def box9517_8_gram6_run0 : Option (Grid 12) := box9517_8_gram6_run0Rows.map Grid.ofRows
private theorem box9517_8_gram6_run0_eq : (box9517_8_gram5_left.bind (run row9517Orientation.signs 21 0xb26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b265)) = box9517_8_gram6_run0 := by decide +kernel

private theorem box9517_8_gram6_run : box9517_8_gram5_left.bind (run row9517Orientation.signs 21 0xb26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b265) = box9517_8_gram6_run0 :=
  box9517_8_gram6_run0_eq

private def box9517_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram6_run0 0 0 6 9 (-71693881273669) false).map Grid.toRows)
private def box9517_8_gram6_left : Option (Grid 12) := box9517_8_gram6_leftRows.map Grid.ofRows
private theorem box9517_8_gram6_left_eq : splitChild? row9517Orientation.signs box9517_8_gram6_run0 0 0 6 9 (-71693881273669) false = box9517_8_gram6_left := by decide +kernel

private def box9517_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram6_run0 0 0 6 9 (-71693881273669) true).map Grid.toRows)
private def box9517_8_gram6_right : Option (Grid 12) := box9517_8_gram6_rightRows.map Grid.ofRows
private theorem box9517_8_gram6_right_eq : splitChild? row9517Orientation.signs box9517_8_gram6_run0 0 0 6 9 (-71693881273669) true = box9517_8_gram6_right := by decide +kernel

private def box9517_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram6_left.bind (run row9517Orientation.signs 25 0x1084814343824082804282314031438021304310321082b981962184986481434382408286b982b992b682b6b965926565b2))).map Grid.toRows)
private def box9517_8_gram7_run0 : Option (Grid 12) := box9517_8_gram7_run0Rows.map Grid.ofRows
private theorem box9517_8_gram7_run0_eq : (box9517_8_gram6_left.bind (run row9517Orientation.signs 25 0x1084814343824082804282314031438021304310321082b981962184986481434382408286b982b992b682b6b965926565b2)) = box9517_8_gram7_run0 := by decide +kernel

private theorem box9517_8_gram7_run : box9517_8_gram6_left.bind (run row9517Orientation.signs 25 0x1084814343824082804282314031438021304310321082b981962184986481434382408286b982b992b682b6b965926565b2) = box9517_8_gram7_run0 :=
  box9517_8_gram7_run0_eq

def box9517_8_gram7 : Tree 12 := .close 25 0x1084814343824082804282314031438021304310321082b981962184986481434382408286b982b992b682b6b965926565b2
private theorem box9517_8_gram7_checked : box9517_8_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box9517_8_gram7_run (by decide +kernel)

private def box9517_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694))).map Grid.toRows)
private def box9517_8_gram8_run0 : Option (Grid 12) := box9517_8_gram8_run0Rows.map Grid.ofRows
private theorem box9517_8_gram8_run0_eq : (box9517_8_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694)) = box9517_8_gram8_run0 := by decide +kernel

private theorem box9517_8_gram8_run : box9517_8_gram6_right.bind (run row9517Orientation.signs 3 0x86b9b9658694) = box9517_8_gram8_run0 :=
  box9517_8_gram8_run0_eq

def box9517_8_gram8 : Tree 12 := .close 3 0x86b9b9658694
private theorem box9517_8_gram8_checked : box9517_8_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram8_run (by decide +kernel)

def box9517_8_gram6 : Tree 12 := .split 21 0xb26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b26565b2b265 6 9 (-71693881273669) box9517_8_gram7 box9517_8_gram8
private theorem box9517_8_gram6_checked : box9517_8_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram6_run box9517_8_gram6_left_eq box9517_8_gram6_right_eq box9517_8_gram7_checked box9517_8_gram8_checked

private def box9517_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265))).map Grid.toRows)
private def box9517_8_gram9_run0 : Option (Grid 12) := box9517_8_gram9_run0Rows.map Grid.ofRows
private theorem box9517_8_gram9_run0_eq : (box9517_8_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265)) = box9517_8_gram9_run0 := by decide +kernel

private theorem box9517_8_gram9_run : box9517_8_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265) = box9517_8_gram9_run0 :=
  box9517_8_gram9_run0_eq

private def box9517_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram9_run0 0 0 6 9 (-71693881273669) false).map Grid.toRows)
private def box9517_8_gram9_left : Option (Grid 12) := box9517_8_gram9_leftRows.map Grid.ofRows
private theorem box9517_8_gram9_left_eq : splitChild? row9517Orientation.signs box9517_8_gram9_run0 0 0 6 9 (-71693881273669) false = box9517_8_gram9_left := by decide +kernel

private def box9517_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram9_run0 0 0 6 9 (-71693881273669) true).map Grid.toRows)
private def box9517_8_gram9_right : Option (Grid 12) := box9517_8_gram9_rightRows.map Grid.ofRows
private theorem box9517_8_gram9_right_eq : splitChild? row9517Orientation.signs box9517_8_gram9_run0 0 0 6 9 (-71693881273669) true = box9517_8_gram9_right := by decide +kernel

private theorem box9517_8_gram10_run : box9517_8_gram9_left.bind (run row9517Orientation.signs 0 0x0) = box9517_8_gram9_left :=
  run_from_zero row9517Orientation.signs 0 box9517_8_gram9_left

private def box9517_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram9_left 0 0 5 6 (91561698861648) false).map Grid.toRows)
private def box9517_8_gram10_left : Option (Grid 12) := box9517_8_gram10_leftRows.map Grid.ofRows
private theorem box9517_8_gram10_left_eq : splitChild? row9517Orientation.signs box9517_8_gram9_left 0 0 5 6 (91561698861648) false = box9517_8_gram10_left := by decide +kernel

private def box9517_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram9_left 0 0 5 6 (91561698861648) true).map Grid.toRows)
private def box9517_8_gram10_right : Option (Grid 12) := box9517_8_gram10_rightRows.map Grid.ofRows
private theorem box9517_8_gram10_right_eq : splitChild? row9517Orientation.signs box9517_8_gram9_left 0 0 5 6 (91561698861648) true = box9517_8_gram10_right := by decide +kernel

private def box9517_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265))).map Grid.toRows)
private def box9517_8_gram11_run0 : Option (Grid 12) := box9517_8_gram11_run0Rows.map Grid.ofRows
private theorem box9517_8_gram11_run0_eq : (box9517_8_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265)) = box9517_8_gram11_run0 := by decide +kernel

private theorem box9517_8_gram11_run : box9517_8_gram10_left.bind (run row9517Orientation.signs 2 0xb062b265) = box9517_8_gram11_run0 :=
  box9517_8_gram11_run0_eq

private def box9517_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram11_run0 0 0 6 9 (-94263702111542) false).map Grid.toRows)
private def box9517_8_gram11_left : Option (Grid 12) := box9517_8_gram11_leftRows.map Grid.ofRows
private theorem box9517_8_gram11_left_eq : splitChild? row9517Orientation.signs box9517_8_gram11_run0 0 0 6 9 (-94263702111542) false = box9517_8_gram11_left := by decide +kernel

private def box9517_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram11_run0 0 0 6 9 (-94263702111542) true).map Grid.toRows)
private def box9517_8_gram11_right : Option (Grid 12) := box9517_8_gram11_rightRows.map Grid.ofRows
private theorem box9517_8_gram11_right_eq : splitChild? row9517Orientation.signs box9517_8_gram11_run0 0 0 6 9 (-94263702111542) true = box9517_8_gram11_right := by decide +kernel

private def box9517_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram11_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765))).map Grid.toRows)
private def box9517_8_gram12_run0 : Option (Grid 12) := box9517_8_gram12_run0Rows.map Grid.ofRows
private theorem box9517_8_gram12_run0_eq : (box9517_8_gram11_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765)) = box9517_8_gram12_run0 := by decide +kernel

private theorem box9517_8_gram12_run : box9517_8_gram11_left.bind (run row9517Orientation.signs 4 0x75a997a575a99765) = box9517_8_gram12_run0 :=
  box9517_8_gram12_run0_eq

private def box9517_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram12_run0 0 0 5 6 (80006588117722) false).map Grid.toRows)
private def box9517_8_gram12_left : Option (Grid 12) := box9517_8_gram12_leftRows.map Grid.ofRows
private theorem box9517_8_gram12_left_eq : splitChild? row9517Orientation.signs box9517_8_gram12_run0 0 0 5 6 (80006588117722) false = box9517_8_gram12_left := by decide +kernel

private def box9517_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram12_run0 0 0 5 6 (80006588117722) true).map Grid.toRows)
private def box9517_8_gram12_right : Option (Grid 12) := box9517_8_gram12_rightRows.map Grid.ofRows
private theorem box9517_8_gram12_right_eq : splitChild? row9517Orientation.signs box9517_8_gram12_run0 0 0 5 6 (80006588117722) true = box9517_8_gram12_right := by decide +kernel

private def box9517_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram12_left.bind (run row9517Orientation.signs 2 0xb062b265))).map Grid.toRows)
private def box9517_8_gram13_run0 : Option (Grid 12) := box9517_8_gram13_run0Rows.map Grid.ofRows
private theorem box9517_8_gram13_run0_eq : (box9517_8_gram12_left.bind (run row9517Orientation.signs 2 0xb062b265)) = box9517_8_gram13_run0 := by decide +kernel

private theorem box9517_8_gram13_run : box9517_8_gram12_left.bind (run row9517Orientation.signs 2 0xb062b265) = box9517_8_gram13_run0 :=
  box9517_8_gram13_run0_eq

private def box9517_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram13_run0 0 0 6 9 (-105548612530479) false).map Grid.toRows)
private def box9517_8_gram13_left : Option (Grid 12) := box9517_8_gram13_leftRows.map Grid.ofRows
private theorem box9517_8_gram13_left_eq : splitChild? row9517Orientation.signs box9517_8_gram13_run0 0 0 6 9 (-105548612530479) false = box9517_8_gram13_left := by decide +kernel

private def box9517_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram13_run0 0 0 6 9 (-105548612530479) true).map Grid.toRows)
private def box9517_8_gram13_right : Option (Grid 12) := box9517_8_gram13_rightRows.map Grid.ofRows
private theorem box9517_8_gram13_right_eq : splitChild? row9517Orientation.signs box9517_8_gram13_run0 0 0 6 9 (-105548612530479) true = box9517_8_gram13_right := by decide +kernel

private def box9517_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram13_left.bind (run row9517Orientation.signs 10 0x431040b8b496b9a5b4a2ba92a496a695ba759265))).map Grid.toRows)
private def box9517_8_gram14_run0 : Option (Grid 12) := box9517_8_gram14_run0Rows.map Grid.ofRows
private theorem box9517_8_gram14_run0_eq : (box9517_8_gram13_left.bind (run row9517Orientation.signs 10 0x431040b8b496b9a5b4a2ba92a496a695ba759265)) = box9517_8_gram14_run0 := by decide +kernel

private theorem box9517_8_gram14_run : box9517_8_gram13_left.bind (run row9517Orientation.signs 10 0x431040b8b496b9a5b4a2ba92a496a695ba759265) = box9517_8_gram14_run0 :=
  box9517_8_gram14_run0_eq

def box9517_8_gram14 : Tree 12 := .close 10 0x431040b8b496b9a5b4a2ba92a496a695ba759265
private theorem box9517_8_gram14_checked : box9517_8_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box9517_8_gram14_run (by decide +kernel)

private def box9517_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram13_right.bind (run row9517Orientation.signs 4 0x431040b8b496b965))).map Grid.toRows)
private def box9517_8_gram15_run0 : Option (Grid 12) := box9517_8_gram15_run0Rows.map Grid.ofRows
private theorem box9517_8_gram15_run0_eq : (box9517_8_gram13_right.bind (run row9517Orientation.signs 4 0x431040b8b496b965)) = box9517_8_gram15_run0 := by decide +kernel

private theorem box9517_8_gram15_run : box9517_8_gram13_right.bind (run row9517Orientation.signs 4 0x431040b8b496b965) = box9517_8_gram15_run0 :=
  box9517_8_gram15_run0_eq

def box9517_8_gram15 : Tree 12 := .close 4 0x431040b8b496b965
private theorem box9517_8_gram15_checked : box9517_8_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram15_run (by decide +kernel)

def box9517_8_gram13 : Tree 12 := .split 2 0xb062b265 6 9 (-105548612530479) box9517_8_gram14 box9517_8_gram15
private theorem box9517_8_gram13_checked : box9517_8_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram13_run box9517_8_gram13_left_eq box9517_8_gram13_right_eq box9517_8_gram14_checked box9517_8_gram15_checked

private def box9517_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram12_right.bind (run row9517Orientation.signs 13 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052))).map Grid.toRows)
private def box9517_8_gram16_run0 : Option (Grid 12) := box9517_8_gram16_run0Rows.map Grid.ofRows
private theorem box9517_8_gram16_run0_eq : (box9517_8_gram12_right.bind (run row9517Orientation.signs 13 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052)) = box9517_8_gram16_run0 := by decide +kernel

private theorem box9517_8_gram16_run : box9517_8_gram12_right.bind (run row9517Orientation.signs 13 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052) = box9517_8_gram16_run0 :=
  box9517_8_gram16_run0_eq

def box9517_8_gram16 : Tree 12 := .close 13 0x431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052
private theorem box9517_8_gram16_checked : box9517_8_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram16_run (by decide +kernel)

def box9517_8_gram12 : Tree 12 := .split 4 0x75a997a575a99765 5 6 (80006588117722) box9517_8_gram13 box9517_8_gram16
private theorem box9517_8_gram12_checked : box9517_8_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram12_run box9517_8_gram12_left_eq box9517_8_gram12_right_eq box9517_8_gram13_checked box9517_8_gram16_checked

private def box9517_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram11_right.bind (run row9517Orientation.signs 8 0x40314380431040b8b496b48686b9b965))).map Grid.toRows)
private def box9517_8_gram17_run0 : Option (Grid 12) := box9517_8_gram17_run0Rows.map Grid.ofRows
private theorem box9517_8_gram17_run0_eq : (box9517_8_gram11_right.bind (run row9517Orientation.signs 8 0x40314380431040b8b496b48686b9b965)) = box9517_8_gram17_run0 := by decide +kernel

private theorem box9517_8_gram17_run : box9517_8_gram11_right.bind (run row9517Orientation.signs 8 0x40314380431040b8b496b48686b9b965) = box9517_8_gram17_run0 :=
  box9517_8_gram17_run0_eq

def box9517_8_gram17 : Tree 12 := .close 8 0x40314380431040b8b496b48686b9b965
private theorem box9517_8_gram17_checked : box9517_8_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram17_run (by decide +kernel)

def box9517_8_gram11 : Tree 12 := .split 2 0xb062b265 6 9 (-94263702111542) box9517_8_gram12 box9517_8_gram17
private theorem box9517_8_gram11_checked : box9517_8_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram11_run box9517_8_gram11_left_eq box9517_8_gram11_right_eq box9517_8_gram12_checked box9517_8_gram17_checked

private def box9517_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram10_right.bind (run row9517Orientation.signs 18 0x92ba75a997a5ba7575a997a575a997a575a997a5b06275a982b697657465b26550626052))).map Grid.toRows)
private def box9517_8_gram18_run0 : Option (Grid 12) := box9517_8_gram18_run0Rows.map Grid.ofRows
private theorem box9517_8_gram18_run0_eq : (box9517_8_gram10_right.bind (run row9517Orientation.signs 18 0x92ba75a997a5ba7575a997a575a997a575a997a5b06275a982b697657465b26550626052)) = box9517_8_gram18_run0 := by decide +kernel

private theorem box9517_8_gram18_run : box9517_8_gram10_right.bind (run row9517Orientation.signs 18 0x92ba75a997a5ba7575a997a575a997a575a997a5b06275a982b697657465b26550626052) = box9517_8_gram18_run0 :=
  box9517_8_gram18_run0_eq

private def box9517_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram18_run0 0 0 6 9 (-94263702111542) false).map Grid.toRows)
private def box9517_8_gram18_left : Option (Grid 12) := box9517_8_gram18_leftRows.map Grid.ofRows
private theorem box9517_8_gram18_left_eq : splitChild? row9517Orientation.signs box9517_8_gram18_run0 0 0 6 9 (-94263702111542) false = box9517_8_gram18_left := by decide +kernel

private def box9517_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_8_gram18_run0 0 0 6 9 (-94263702111542) true).map Grid.toRows)
private def box9517_8_gram18_right : Option (Grid 12) := box9517_8_gram18_rightRows.map Grid.ofRows
private theorem box9517_8_gram18_right_eq : splitChild? row9517Orientation.signs box9517_8_gram18_run0 0 0 6 9 (-94263702111542) true = box9517_8_gram18_right := by decide +kernel

private def box9517_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram18_left.bind (run row9517Orientation.signs 31 0x40a990b8b09890b7a4977496b9a597a5ba75b0847054b4a2ba92a082a842a042904282b975a9b496a4967496547697a5a695a295a0959765926590659042))).map Grid.toRows)
private def box9517_8_gram19_run0 : Option (Grid 12) := box9517_8_gram19_run0Rows.map Grid.ofRows
private theorem box9517_8_gram19_run0_eq : (box9517_8_gram18_left.bind (run row9517Orientation.signs 31 0x40a990b8b09890b7a4977496b9a597a5ba75b0847054b4a2ba92a082a842a042904282b975a9b496a4967496547697a5a695a295a0959765926590659042)) = box9517_8_gram19_run0 := by decide +kernel

private theorem box9517_8_gram19_run : box9517_8_gram18_left.bind (run row9517Orientation.signs 31 0x40a990b8b09890b7a4977496b9a597a5ba75b0847054b4a2ba92a082a842a042904282b975a9b496a4967496547697a5a695a295a0959765926590659042) = box9517_8_gram19_run0 :=
  box9517_8_gram19_run0_eq

def box9517_8_gram19 : Tree 12 := .close 31 0x40a990b8b09890b7a4977496b9a597a5ba75b0847054b4a2ba92a082a842a042904282b975a9b496a4967496547697a5a695a295a0959765926590659042
private theorem box9517_8_gram19_checked : box9517_8_gram19.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box9517_8_gram19_run (by decide +kernel)

private def box9517_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram18_right.bind (run row9517Orientation.signs 12 0x40834382408282313280824082b68196986486b986949164))).map Grid.toRows)
private def box9517_8_gram20_run0 : Option (Grid 12) := box9517_8_gram20_run0Rows.map Grid.ofRows
private theorem box9517_8_gram20_run0_eq : (box9517_8_gram18_right.bind (run row9517Orientation.signs 12 0x40834382408282313280824082b68196986486b986949164)) = box9517_8_gram20_run0 := by decide +kernel

private theorem box9517_8_gram20_run : box9517_8_gram18_right.bind (run row9517Orientation.signs 12 0x40834382408282313280824082b68196986486b986949164) = box9517_8_gram20_run0 :=
  box9517_8_gram20_run0_eq

def box9517_8_gram20 : Tree 12 := .close 12 0x40834382408282313280824082b68196986486b986949164
private theorem box9517_8_gram20_checked : box9517_8_gram20.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram20_run (by decide +kernel)

def box9517_8_gram18 : Tree 12 := .split 18 0x92ba75a997a5ba7575a997a575a997a575a997a5b06275a982b697657465b26550626052 6 9 (-94263702111542) box9517_8_gram19 box9517_8_gram20
private theorem box9517_8_gram18_checked : box9517_8_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box9517_8_gram18_run box9517_8_gram18_left_eq box9517_8_gram18_right_eq box9517_8_gram19_checked box9517_8_gram20_checked

def box9517_8_gram10 : Tree 12 := .split 0 0x0 5 6 (91561698861648) box9517_8_gram11 box9517_8_gram18
private theorem box9517_8_gram10_checked : box9517_8_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram10_run box9517_8_gram10_left_eq box9517_8_gram10_right_eq box9517_8_gram11_checked box9517_8_gram18_checked

private def box9517_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram9_right.bind (run row9517Orientation.signs 13 0x312021b6b186819461949684b1849184986486b9819686949164))).map Grid.toRows)
private def box9517_8_gram21_run0 : Option (Grid 12) := box9517_8_gram21_run0Rows.map Grid.ofRows
private theorem box9517_8_gram21_run0_eq : (box9517_8_gram9_right.bind (run row9517Orientation.signs 13 0x312021b6b186819461949684b1849184986486b9819686949164)) = box9517_8_gram21_run0 := by decide +kernel

private theorem box9517_8_gram21_run : box9517_8_gram9_right.bind (run row9517Orientation.signs 13 0x312021b6b186819461949684b1849184986486b9819686949164) = box9517_8_gram21_run0 :=
  box9517_8_gram21_run0_eq

def box9517_8_gram21 : Tree 12 := .close 13 0x312021b6b186819461949684b1849184986486b9819686949164
private theorem box9517_8_gram21_checked : box9517_8_gram21.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram21_run (by decide +kernel)

def box9517_8_gram9 : Tree 12 := .split 3 0xb4877465b265 6 9 (-71693881273669) box9517_8_gram10 box9517_8_gram21
private theorem box9517_8_gram9_checked : box9517_8_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_8_gram9_run box9517_8_gram9_left_eq box9517_8_gram9_right_eq box9517_8_gram10_checked box9517_8_gram21_checked

def box9517_8_gram5 : Tree 12 := .split 9 0x824121306084324043108694403143804310 5 6 (68451477373796) box9517_8_gram6 box9517_8_gram9
private theorem box9517_8_gram5_checked : box9517_8_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_8_gram5_run box9517_8_gram5_left_eq box9517_8_gram5_right_eq box9517_8_gram6_checked box9517_8_gram9_checked

def box9517_8_gram1 : Tree 12 := .split 5 0x40314310403143804310 6 9 (-116833522949415) box9517_8_gram2 box9517_8_gram5
private theorem box9517_8_gram1_checked : box9517_8_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_8_gram1_run box9517_8_gram1_left_eq box9517_8_gram1_right_eq box9517_8_gram2_checked box9517_8_gram5_checked

private def box9517_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram0_right.bind (run row9517Orientation.signs 32 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b2658764865463547083546387536543536250626031403143808540324085b653648654635454635362506240313240b18460848174865463545463536263426571437175614031438032404310b48774655164403143804310))).map Grid.toRows)
private def box9517_8_gram22_run0 : Option (Grid 12) := box9517_8_gram22_run0Rows.map Grid.ofRows
private theorem box9517_8_gram22_run0_eq : (box9517_8_gram0_right.bind (run row9517Orientation.signs 32 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b2658764865463547083546387536543536250626031403143808540324085b653648654635454635362506240313240b18460848174865463545463536263426571437175614031438032404310b48774655164403143804310)) = box9517_8_gram22_run0 := by decide +kernel

private def box9517_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram22_run0.bind (run row9517Orientation.signs 32 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b265876486546354708354638753654353625062603140314380))).map Grid.toRows)
private def box9517_8_gram22_run32 : Option (Grid 12) := box9517_8_gram22_run32Rows.map Grid.ofRows
private theorem box9517_8_gram22_run32_eq : (box9517_8_gram22_run0.bind (run row9517Orientation.signs 32 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b265876486546354708354638753654353625062603140314380)) = box9517_8_gram22_run32 := by decide +kernel

private def box9517_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_8_gram22_run32.bind (run row9517Orientation.signs 3 0x60b5b065b084))).map Grid.toRows)
private def box9517_8_gram22_run64 : Option (Grid 12) := box9517_8_gram22_run64Rows.map Grid.ofRows
private theorem box9517_8_gram22_run64_eq : (box9517_8_gram22_run32.bind (run row9517Orientation.signs 3 0x60b5b065b084)) = box9517_8_gram22_run64 := by decide +kernel

private theorem box9517_8_gram22_run : box9517_8_gram0_right.bind (run row9517Orientation.signs 67 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b2658764865463547083546387536543536250626031403143808540324085b653648654635454635362506240313240b18460848174865463545463536263426571437175614031438032404310b48774655164403143804310) = box9517_8_gram22_run64 :=
  run_from_eq row9517Orientation.signs 32 35 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b2658764865463547083546387536543536250626031403143808540324085b653648654635454635362506240313240b18460848174865463545463536263426571437175614031438032404310b48774655164403143804310 box9517_8_gram22_run0_eq (run_from_eq row9517Orientation.signs 32 3 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b265876486546354708354638753654353625062603140314380 box9517_8_gram22_run32_eq (box9517_8_gram22_run64_eq))

def box9517_8_gram22 : Tree 12 := .close 67 0x60b5b065b0848054546353625062b05260526571b06160314031758043803240b1875187508785b686b54375b2658764865463547083546387536543536250626031403143808540324085b653648654635454635362506240313240b18460848174865463545463536263426571437175614031438032404310b48774655164403143804310
private theorem box9517_8_gram22_checked : box9517_8_gram22.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_8_gram22_run (by decide +kernel)

def box9517_8_gram0 : Tree 12 := .split 27 0x40314380431040314380431040314380431040314380431040314380431040314380431032104031438021404310a8b785b750424021 5 6 (114671920349500) box9517_8_gram1 box9517_8_gram22
private theorem box9517_8_gram0_checked : box9517_8_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_8_start = true :=
  Tree.checkToFrom_split_eq box9517_8_gram0_run box9517_8_gram0_left_eq box9517_8_gram0_right_eq box9517_8_gram1_checked box9517_8_gram22_checked

def box9517_8 : CoherenceTree 12 := .box box9517_8_gram0

theorem box9517_8_checked : box9517_8.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box9517_8_gram0)
    box9517_8_start_eq box9517_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
