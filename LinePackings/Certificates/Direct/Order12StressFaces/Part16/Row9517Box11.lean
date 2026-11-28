module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box9517_11_start : Option (Grid 12) := box9517_11_startRows.map Grid.ofRows
private theorem box9517_11_start_eq : (some (angleStart row9517Pattern row9517Cuts (207851678114774, 208221114021707))) = box9517_11_start := by decide +kernel

private def box9517_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_start.bind (run row9517Orientation.signs 6 0x40314380b49885b750424021))).map Grid.toRows)
private def box9517_11_gram0_run0 : Option (Grid 12) := box9517_11_gram0_run0Rows.map Grid.ofRows
private theorem box9517_11_gram0_run0_eq : (box9517_11_start.bind (run row9517Orientation.signs 6 0x40314380b49885b750424021)) = box9517_11_gram0_run0 := by decide +kernel

private theorem box9517_11_gram0_run : box9517_11_start.bind (run row9517Orientation.signs 6 0x40314380b49885b750424021) = box9517_11_gram0_run0 :=
  box9517_11_gram0_run0_eq

private def box9517_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram0_run0 0 0 5 6 (115052523533644) false).map Grid.toRows)
private def box9517_11_gram0_left : Option (Grid 12) := box9517_11_gram0_leftRows.map Grid.ofRows
private theorem box9517_11_gram0_left_eq : splitChild? row9517Orientation.signs box9517_11_gram0_run0 0 0 5 6 (115052523533644) false = box9517_11_gram0_left := by decide +kernel

private def box9517_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram0_run0 0 0 5 6 (115052523533644) true).map Grid.toRows)
private def box9517_11_gram0_right : Option (Grid 12) := box9517_11_gram0_rightRows.map Grid.ofRows
private theorem box9517_11_gram0_right_eq : splitChild? row9517Orientation.signs box9517_11_gram0_run0 0 0 5 6 (115052523533644) true = box9517_11_gram0_right := by decide +kernel

private def box9517_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram0_left.bind (run row9517Orientation.signs 32 0x4031438021404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310))).map Grid.toRows)
private def box9517_11_gram1_run0 : Option (Grid 12) := box9517_11_gram1_run0Rows.map Grid.ofRows
private theorem box9517_11_gram1_run0_eq : (box9517_11_gram0_left.bind (run row9517Orientation.signs 32 0x4031438021404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310)) = box9517_11_gram1_run0 := by decide +kernel

private def box9517_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram1_run0.bind (run row9517Orientation.signs 2 0x40314380))).map Grid.toRows)
private def box9517_11_gram1_run32 : Option (Grid 12) := box9517_11_gram1_run32Rows.map Grid.ofRows
private theorem box9517_11_gram1_run32_eq : (box9517_11_gram1_run0.bind (run row9517Orientation.signs 2 0x40314380)) = box9517_11_gram1_run32 := by decide +kernel

private theorem box9517_11_gram1_run : box9517_11_gram0_left.bind (run row9517Orientation.signs 34 0x4031438021404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310) = box9517_11_gram1_run32 :=
  run_from_eq row9517Orientation.signs 32 2 0x4031438021404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310 box9517_11_gram1_run0_eq (box9517_11_gram1_run32_eq)

private def box9517_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram1_run32 0 0 6 9 (-118922601472235) false).map Grid.toRows)
private def box9517_11_gram1_left : Option (Grid 12) := box9517_11_gram1_leftRows.map Grid.ofRows
private theorem box9517_11_gram1_left_eq : splitChild? row9517Orientation.signs box9517_11_gram1_run32 0 0 6 9 (-118922601472235) false = box9517_11_gram1_left := by decide +kernel

private def box9517_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram1_run32 0 0 6 9 (-118922601472235) true).map Grid.toRows)
private def box9517_11_gram1_right : Option (Grid 12) := box9517_11_gram1_rightRows.map Grid.ofRows
private theorem box9517_11_gram1_right_eq : splitChild? row9517Orientation.signs box9517_11_gram1_run32 0 0 6 9 (-118922601472235) true = box9517_11_gram1_right := by decide +kernel

private def box9517_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram1_left.bind (run row9517Orientation.signs 6 0x75a997a575a997a575a997b6))).map Grid.toRows)
private def box9517_11_gram2_run0 : Option (Grid 12) := box9517_11_gram2_run0Rows.map Grid.ofRows
private theorem box9517_11_gram2_run0_eq : (box9517_11_gram1_left.bind (run row9517Orientation.signs 6 0x75a997a575a997a575a997b6)) = box9517_11_gram2_run0 := by decide +kernel

private theorem box9517_11_gram2_run : box9517_11_gram1_left.bind (run row9517Orientation.signs 6 0x75a997a575a997a575a997b6) = box9517_11_gram2_run0 :=
  box9517_11_gram2_run0_eq

private def box9517_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram2_run0 0 0 5 6 (70274246969371) false).map Grid.toRows)
private def box9517_11_gram2_left : Option (Grid 12) := box9517_11_gram2_leftRows.map Grid.ofRows
private theorem box9517_11_gram2_left_eq : splitChild? row9517Orientation.signs box9517_11_gram2_run0 0 0 5 6 (70274246969371) false = box9517_11_gram2_left := by decide +kernel

private def box9517_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram2_run0 0 0 5 6 (70274246969371) true).map Grid.toRows)
private def box9517_11_gram2_right : Option (Grid 12) := box9517_11_gram2_rightRows.map Grid.ofRows
private theorem box9517_11_gram2_right_eq : splitChild? row9517Orientation.signs box9517_11_gram2_run0 0 0 5 6 (70274246969371) true = box9517_11_gram2_right := by decide +kernel

private def box9517_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram2_left.bind (run row9517Orientation.signs 5 0xb26565b2b26565b2b265))).map Grid.toRows)
private def box9517_11_gram3_run0 : Option (Grid 12) := box9517_11_gram3_run0Rows.map Grid.ofRows
private theorem box9517_11_gram3_run0_eq : (box9517_11_gram2_left.bind (run row9517Orientation.signs 5 0xb26565b2b26565b2b265)) = box9517_11_gram3_run0 := by decide +kernel

private theorem box9517_11_gram3_run : box9517_11_gram2_left.bind (run row9517Orientation.signs 5 0xb26565b2b26565b2b265) = box9517_11_gram3_run0 :=
  box9517_11_gram3_run0_eq

def box9517_11_gram3 : Tree 12 := .close 5 0xb26565b2b26565b2b265
private theorem box9517_11_gram3_checked : box9517_11_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_11_gram3_run (by decide +kernel)

private def box9517_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram2_right.bind (run row9517Orientation.signs 6 0x97a575a997a575a997a59765))).map Grid.toRows)
private def box9517_11_gram4_run0 : Option (Grid 12) := box9517_11_gram4_run0Rows.map Grid.ofRows
private theorem box9517_11_gram4_run0_eq : (box9517_11_gram2_right.bind (run row9517Orientation.signs 6 0x97a575a997a575a997a59765)) = box9517_11_gram4_run0 := by decide +kernel

private theorem box9517_11_gram4_run : box9517_11_gram2_right.bind (run row9517Orientation.signs 6 0x97a575a997a575a997a59765) = box9517_11_gram4_run0 :=
  box9517_11_gram4_run0_eq

def box9517_11_gram4 : Tree 12 := .close 6 0x97a575a997a575a997a59765
private theorem box9517_11_gram4_checked : box9517_11_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_11_gram4_run (by decide +kernel)

def box9517_11_gram2 : Tree 12 := .split 6 0x75a997a575a997a575a997b6 5 6 (70274246969371) box9517_11_gram3 box9517_11_gram4
private theorem box9517_11_gram2_checked : box9517_11_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_11_gram2_run box9517_11_gram2_left_eq box9517_11_gram2_right_eq box9517_11_gram3_checked box9517_11_gram4_checked

private def box9517_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram1_right.bind (run row9517Orientation.signs 5 0x60848143869440314310))).map Grid.toRows)
private def box9517_11_gram5_run0 : Option (Grid 12) := box9517_11_gram5_run0Rows.map Grid.ofRows
private theorem box9517_11_gram5_run0_eq : (box9517_11_gram1_right.bind (run row9517Orientation.signs 5 0x60848143869440314310)) = box9517_11_gram5_run0 := by decide +kernel

private theorem box9517_11_gram5_run : box9517_11_gram1_right.bind (run row9517Orientation.signs 5 0x60848143869440314310) = box9517_11_gram5_run0 :=
  box9517_11_gram5_run0_eq

private def box9517_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram5_run0 0 0 5 6 (70274246969371) false).map Grid.toRows)
private def box9517_11_gram5_left : Option (Grid 12) := box9517_11_gram5_leftRows.map Grid.ofRows
private theorem box9517_11_gram5_left_eq : splitChild? row9517Orientation.signs box9517_11_gram5_run0 0 0 5 6 (70274246969371) false = box9517_11_gram5_left := by decide +kernel

private def box9517_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram5_run0 0 0 5 6 (70274246969371) true).map Grid.toRows)
private def box9517_11_gram5_right : Option (Grid 12) := box9517_11_gram5_rightRows.map Grid.ofRows
private theorem box9517_11_gram5_right_eq : splitChild? row9517Orientation.signs box9517_11_gram5_run0 0 0 5 6 (70274246969371) true = box9517_11_gram5_right := by decide +kernel

private def box9517_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram5_left.bind (run row9517Orientation.signs 5 0xb26565b2b26565b2b265))).map Grid.toRows)
private def box9517_11_gram6_run0 : Option (Grid 12) := box9517_11_gram6_run0Rows.map Grid.ofRows
private theorem box9517_11_gram6_run0_eq : (box9517_11_gram5_left.bind (run row9517Orientation.signs 5 0xb26565b2b26565b2b265)) = box9517_11_gram6_run0 := by decide +kernel

private theorem box9517_11_gram6_run : box9517_11_gram5_left.bind (run row9517Orientation.signs 5 0xb26565b2b26565b2b265) = box9517_11_gram6_run0 :=
  box9517_11_gram6_run0_eq

def box9517_11_gram6 : Tree 12 := .close 5 0xb26565b2b26565b2b265
private theorem box9517_11_gram6_checked : box9517_11_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box9517_11_gram6_run (by decide +kernel)

private def box9517_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram5_right.bind (run row9517Orientation.signs 1 0xb265))).map Grid.toRows)
private def box9517_11_gram7_run0 : Option (Grid 12) := box9517_11_gram7_run0Rows.map Grid.ofRows
private theorem box9517_11_gram7_run0_eq : (box9517_11_gram5_right.bind (run row9517Orientation.signs 1 0xb265)) = box9517_11_gram7_run0 := by decide +kernel

private theorem box9517_11_gram7_run : box9517_11_gram5_right.bind (run row9517Orientation.signs 1 0xb265) = box9517_11_gram7_run0 :=
  box9517_11_gram7_run0_eq

private def box9517_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram7_run0 0 0 6 9 (-74273345197499) false).map Grid.toRows)
private def box9517_11_gram7_left : Option (Grid 12) := box9517_11_gram7_leftRows.map Grid.ofRows
private theorem box9517_11_gram7_left_eq : splitChild? row9517Orientation.signs box9517_11_gram7_run0 0 0 6 9 (-74273345197499) false = box9517_11_gram7_left := by decide +kernel

private def box9517_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram7_run0 0 0 6 9 (-74273345197499) true).map Grid.toRows)
private def box9517_11_gram7_right : Option (Grid 12) := box9517_11_gram7_rightRows.map Grid.ofRows
private theorem box9517_11_gram7_right_eq : splitChild? row9517Orientation.signs box9517_11_gram7_run0 0 0 6 9 (-74273345197499) true = box9517_11_gram7_right := by decide +kernel

private theorem box9517_11_gram8_run : box9517_11_gram7_left.bind (run row9517Orientation.signs 0 0x0) = box9517_11_gram7_left :=
  run_from_zero row9517Orientation.signs 0 box9517_11_gram7_left

private def box9517_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram7_left 0 0 5 6 (92663385251507) false).map Grid.toRows)
private def box9517_11_gram8_left : Option (Grid 12) := box9517_11_gram8_leftRows.map Grid.ofRows
private theorem box9517_11_gram8_left_eq : splitChild? row9517Orientation.signs box9517_11_gram7_left 0 0 5 6 (92663385251507) false = box9517_11_gram8_left := by decide +kernel

private def box9517_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram7_left 0 0 5 6 (92663385251507) true).map Grid.toRows)
private def box9517_11_gram8_right : Option (Grid 12) := box9517_11_gram8_rightRows.map Grid.ofRows
private theorem box9517_11_gram8_right_eq : splitChild? row9517Orientation.signs box9517_11_gram7_left 0 0 5 6 (92663385251507) true = box9517_11_gram8_right := by decide +kernel

private def box9517_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram8_left.bind (run row9517Orientation.signs 2 0xb062b265))).map Grid.toRows)
private def box9517_11_gram9_run0 : Option (Grid 12) := box9517_11_gram9_run0Rows.map Grid.ofRows
private theorem box9517_11_gram9_run0_eq : (box9517_11_gram8_left.bind (run row9517Orientation.signs 2 0xb062b265)) = box9517_11_gram9_run0 := by decide +kernel

private theorem box9517_11_gram9_run : box9517_11_gram8_left.bind (run row9517Orientation.signs 2 0xb062b265) = box9517_11_gram9_run0 :=
  box9517_11_gram9_run0_eq

private def box9517_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram9_run0 0 0 6 9 (-96597973334867) false).map Grid.toRows)
private def box9517_11_gram9_left : Option (Grid 12) := box9517_11_gram9_leftRows.map Grid.ofRows
private theorem box9517_11_gram9_left_eq : splitChild? row9517Orientation.signs box9517_11_gram9_run0 0 0 6 9 (-96597973334867) false = box9517_11_gram9_left := by decide +kernel

private def box9517_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram9_run0 0 0 6 9 (-96597973334867) true).map Grid.toRows)
private def box9517_11_gram9_right : Option (Grid 12) := box9517_11_gram9_rightRows.map Grid.ofRows
private theorem box9517_11_gram9_right_eq : splitChild? row9517Orientation.signs box9517_11_gram9_run0 0 0 6 9 (-96597973334867) true = box9517_11_gram9_right := by decide +kernel

private def box9517_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram9_left.bind (run row9517Orientation.signs 32 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5b18487b3b36175a997a575a997a5ba7575a97496b47697a5b184b08475a97496b47697a575a9749697a575a997a575a997a5904275a997a575a9b49697659265))).map Grid.toRows)
private def box9517_11_gram10_run0 : Option (Grid 12) := box9517_11_gram10_run0Rows.map Grid.ofRows
private theorem box9517_11_gram10_run0_eq : (box9517_11_gram9_left.bind (run row9517Orientation.signs 32 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5b18487b3b36175a997a575a997a5ba7575a97496b47697a5b184b08475a97496b47697a575a9749697a575a997a575a997a5904275a997a575a9b49697659265)) = box9517_11_gram10_run0 := by decide +kernel

private def box9517_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram10_run0.bind (run row9517Orientation.signs 13 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5))).map Grid.toRows)
private def box9517_11_gram10_run32 : Option (Grid 12) := box9517_11_gram10_run32Rows.map Grid.ofRows
private theorem box9517_11_gram10_run32_eq : (box9517_11_gram10_run0.bind (run row9517Orientation.signs 13 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5)) = box9517_11_gram10_run32 := by decide +kernel

private theorem box9517_11_gram10_run : box9517_11_gram9_left.bind (run row9517Orientation.signs 45 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5b18487b3b36175a997a575a997a5ba7575a97496b47697a5b184b08475a97496b47697a575a9749697a575a997a575a997a5904275a997a575a9b49697659265) = box9517_11_gram10_run32 :=
  run_from_eq row9517Orientation.signs 32 13 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5b18487b3b36175a997a575a997a5ba7575a97496b47697a5b184b08475a97496b47697a575a9749697a575a997a575a997a5904275a997a575a9b49697659265 box9517_11_gram10_run0_eq (box9517_11_gram10_run32_eq)

private def box9517_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram10_run32 0 0 5 6 (81468816110439) false).map Grid.toRows)
private def box9517_11_gram10_left : Option (Grid 12) := box9517_11_gram10_leftRows.map Grid.ofRows
private theorem box9517_11_gram10_left_eq : splitChild? row9517Orientation.signs box9517_11_gram10_run32 0 0 5 6 (81468816110439) false = box9517_11_gram10_left := by decide +kernel

private def box9517_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram10_run32 0 0 5 6 (81468816110439) true).map Grid.toRows)
private def box9517_11_gram10_right : Option (Grid 12) := box9517_11_gram10_rightRows.map Grid.ofRows
private theorem box9517_11_gram10_right_eq : splitChild? row9517Orientation.signs box9517_11_gram10_run32 0 0 5 6 (81468816110439) true = box9517_11_gram10_right := by decide +kernel

private def box9517_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram10_left.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b37083ba92b36192ba86b975a9b09890b7b9a597a5ba75b18487b37083ba92b0629042b36192ba75a9b09890b782b6b47697a5ba75b2659265b18487b3ba92b361))).map Grid.toRows)
private def box9517_11_gram11_run0 : Option (Grid 12) := box9517_11_gram11_run0Rows.map Grid.ofRows
private theorem box9517_11_gram11_run0_eq : (box9517_11_gram10_left.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b37083ba92b36192ba86b975a9b09890b7b9a597a5ba75b18487b37083ba92b0629042b36192ba75a9b09890b782b6b47697a5ba75b2659265b18487b3ba92b361)) = box9517_11_gram11_run0 := by decide +kernel

private def box9517_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram11_run0.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b3))).map Grid.toRows)
private def box9517_11_gram11_run32 : Option (Grid 12) := box9517_11_gram11_run32Rows.map Grid.ofRows
private theorem box9517_11_gram11_run32_eq : (box9517_11_gram11_run0.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b3)) = box9517_11_gram11_run32 := by decide +kernel

private def box9517_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram11_run32.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3))).map Grid.toRows)
private def box9517_11_gram11_run64 : Option (Grid 12) := box9517_11_gram11_run64Rows.map Grid.ofRows
private theorem box9517_11_gram11_run64_eq : (box9517_11_gram11_run32.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3)) = box9517_11_gram11_run64 := by decide +kernel

private def box9517_11_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram11_run64.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b0629042))).map Grid.toRows)
private def box9517_11_gram11_run96 : Option (Grid 12) := box9517_11_gram11_run96Rows.map Grid.ofRows
private theorem box9517_11_gram11_run96_eq : (box9517_11_gram11_run64.bind (run row9517Orientation.signs 32 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b0629042)) = box9517_11_gram11_run96 := by decide +kernel

private def box9517_11_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram11_run96.bind (run row9517Orientation.signs 2 0x40828042))).map Grid.toRows)
private def box9517_11_gram11_run128 : Option (Grid 12) := box9517_11_gram11_run128Rows.map Grid.ofRows
private theorem box9517_11_gram11_run128_eq : (box9517_11_gram11_run96.bind (run row9517Orientation.signs 2 0x40828042)) = box9517_11_gram11_run128 := by decide +kernel

private theorem box9517_11_gram11_run : box9517_11_gram10_left.bind (run row9517Orientation.signs 130 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b37083ba92b36192ba86b975a9b09890b7b9a597a5ba75b18487b37083ba92b0629042b36192ba75a9b09890b782b6b47697a5ba75b2659265b18487b3ba92b361) = box9517_11_gram11_run128 :=
  run_from_eq row9517Orientation.signs 32 98 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b37083ba92b36192ba86b975a9b09890b7b9a597a5ba75b18487b37083ba92b0629042b36192ba75a9b09890b782b6b47697a5ba75b2659265b18487b3ba92b361 box9517_11_gram11_run0_eq (run_from_eq row9517Orientation.signs 32 66 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b3 box9517_11_gram11_run32_eq (run_from_eq row9517Orientation.signs 32 34 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3 box9517_11_gram11_run64_eq (run_from_eq row9517Orientation.signs 32 2 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b0629042 box9517_11_gram11_run96_eq (box9517_11_gram11_run128_eq))))

def box9517_11_gram11 : Tree 12 := .close 130 0x4082804282314031438021303210218481434382823140314380213032102184814343824031829043802130321082b990b7b9a597a5ba7521847083ba924382b06290424031829043802130321075a9b09890b7819697a52184608487b370834382b3629042403182902130321092ba86b975a9b09890b78196b9a597a5ba75218487b3ba924382b36282902130321092ba86b982b975a9b09890b78196b9a597a5ba7521847083ba92829092ba86b982b975a9b09890b781969176b9a597a5ba7587b37083ba92b36192ba86b975a9b09890b7b9a597a5ba75b18487b37083ba92b0629042b36192ba75a9b09890b782b6b47697a5ba75b2659265b18487b3ba92b361
private theorem box9517_11_gram11_checked : box9517_11_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box9517_11_gram11_run (by decide +kernel)

private def box9517_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram10_right.bind (run row9517Orientation.signs 18 0x431040b8b496b9a5ba75ba92b092904292ba75a990b7ba759765b2659265ba92b0626052))).map Grid.toRows)
private def box9517_11_gram12_run0 : Option (Grid 12) := box9517_11_gram12_run0Rows.map Grid.ofRows
private theorem box9517_11_gram12_run0_eq : (box9517_11_gram10_right.bind (run row9517Orientation.signs 18 0x431040b8b496b9a5ba75ba92b092904292ba75a990b7ba759765b2659265ba92b0626052)) = box9517_11_gram12_run0 := by decide +kernel

private theorem box9517_11_gram12_run : box9517_11_gram10_right.bind (run row9517Orientation.signs 18 0x431040b8b496b9a5ba75ba92b092904292ba75a990b7ba759765b2659265ba92b0626052) = box9517_11_gram12_run0 :=
  box9517_11_gram12_run0_eq

def box9517_11_gram12 : Tree 12 := .close 18 0x431040b8b496b9a5ba75ba92b092904292ba75a990b7ba759765b2659265ba92b0626052
private theorem box9517_11_gram12_checked : box9517_11_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_11_gram12_run (by decide +kernel)

def box9517_11_gram10 : Tree 12 := .split 45 0x92bab09890b775a9b09890b77496b47697a57083ba9275a997a5b18487b3b36175a997a575a997a5ba7575a97496b47697a5b184b08475a97496b47697a575a9749697a575a997a575a997a5904275a997a575a9b49697659265 5 6 (81468816110439) box9517_11_gram11 box9517_11_gram12
private theorem box9517_11_gram10_checked : box9517_11_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_11_gram10_run box9517_11_gram10_left_eq box9517_11_gram10_right_eq box9517_11_gram11_checked box9517_11_gram12_checked

private def box9517_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram9_right.bind (run row9517Orientation.signs 12 0x421040b82184b06282b6b4968196b486608486b9b9658694))).map Grid.toRows)
private def box9517_11_gram13_run0 : Option (Grid 12) := box9517_11_gram13_run0Rows.map Grid.ofRows
private theorem box9517_11_gram13_run0_eq : (box9517_11_gram9_right.bind (run row9517Orientation.signs 12 0x421040b82184b06282b6b4968196b486608486b9b9658694)) = box9517_11_gram13_run0 := by decide +kernel

private theorem box9517_11_gram13_run : box9517_11_gram9_right.bind (run row9517Orientation.signs 12 0x421040b82184b06282b6b4968196b486608486b9b9658694) = box9517_11_gram13_run0 :=
  box9517_11_gram13_run0_eq

def box9517_11_gram13 : Tree 12 := .close 12 0x421040b82184b06282b6b4968196b486608486b9b9658694
private theorem box9517_11_gram13_checked : box9517_11_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_11_gram13_run (by decide +kernel)

def box9517_11_gram9 : Tree 12 := .split 2 0xb062b265 6 9 (-96597973334867) box9517_11_gram10 box9517_11_gram13
private theorem box9517_11_gram9_checked : box9517_11_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box9517_11_gram9_run box9517_11_gram9_left_eq box9517_11_gram9_right_eq box9517_11_gram10_checked box9517_11_gram13_checked

private def box9517_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram8_right.bind (run row9517Orientation.signs 13 0x75a997a575a997a575a997a5b06275a9b48797657465b2656052))).map Grid.toRows)
private def box9517_11_gram14_run0 : Option (Grid 12) := box9517_11_gram14_run0Rows.map Grid.ofRows
private theorem box9517_11_gram14_run0_eq : (box9517_11_gram8_right.bind (run row9517Orientation.signs 13 0x75a997a575a997a575a997a5b06275a9b48797657465b2656052)) = box9517_11_gram14_run0 := by decide +kernel

private theorem box9517_11_gram14_run : box9517_11_gram8_right.bind (run row9517Orientation.signs 13 0x75a997a575a997a575a997a5b06275a9b48797657465b2656052) = box9517_11_gram14_run0 :=
  box9517_11_gram14_run0_eq

private def box9517_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram14_run0 0 0 6 9 (-96597973334867) false).map Grid.toRows)
private def box9517_11_gram14_left : Option (Grid 12) := box9517_11_gram14_leftRows.map Grid.ofRows
private theorem box9517_11_gram14_left_eq : splitChild? row9517Orientation.signs box9517_11_gram14_run0 0 0 6 9 (-96597973334867) false = box9517_11_gram14_left := by decide +kernel

private def box9517_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_11_gram14_run0 0 0 6 9 (-96597973334867) true).map Grid.toRows)
private def box9517_11_gram14_right : Option (Grid 12) := box9517_11_gram14_rightRows.map Grid.ofRows
private theorem box9517_11_gram14_right_eq : splitChild? row9517Orientation.signs box9517_11_gram14_run0 0 0 6 9 (-96597973334867) true = box9517_11_gram14_right := by decide +kernel

private def box9517_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram14_left.bind (run row9517Orientation.signs 4 0x97a575a997a59765))).map Grid.toRows)
private def box9517_11_gram15_run0 : Option (Grid 12) := box9517_11_gram15_run0Rows.map Grid.ofRows
private theorem box9517_11_gram15_run0_eq : (box9517_11_gram14_left.bind (run row9517Orientation.signs 4 0x97a575a997a59765)) = box9517_11_gram15_run0 := by decide +kernel

private theorem box9517_11_gram15_run : box9517_11_gram14_left.bind (run row9517Orientation.signs 4 0x97a575a997a59765) = box9517_11_gram15_run0 :=
  box9517_11_gram15_run0_eq

def box9517_11_gram15 : Tree 12 := .close 4 0x97a575a997a59765
private theorem box9517_11_gram15_checked : box9517_11_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box9517_11_gram15_run (by decide +kernel)

private def box9517_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram14_right.bind (run row9517Orientation.signs 4 0x8430431040b8b496))).map Grid.toRows)
private def box9517_11_gram16_run0 : Option (Grid 12) := box9517_11_gram16_run0Rows.map Grid.ofRows
private theorem box9517_11_gram16_run0_eq : (box9517_11_gram14_right.bind (run row9517Orientation.signs 4 0x8430431040b8b496)) = box9517_11_gram16_run0 := by decide +kernel

private theorem box9517_11_gram16_run : box9517_11_gram14_right.bind (run row9517Orientation.signs 4 0x8430431040b8b496) = box9517_11_gram16_run0 :=
  box9517_11_gram16_run0_eq

def box9517_11_gram16 : Tree 12 := .close 4 0x8430431040b8b496
private theorem box9517_11_gram16_checked : box9517_11_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box9517_11_gram16_run (by decide +kernel)

def box9517_11_gram14 : Tree 12 := .split 13 0x75a997a575a997a575a997a5b06275a9b48797657465b2656052 6 9 (-96597973334867) box9517_11_gram15 box9517_11_gram16
private theorem box9517_11_gram14_checked : box9517_11_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box9517_11_gram14_run box9517_11_gram14_left_eq box9517_11_gram14_right_eq box9517_11_gram15_checked box9517_11_gram16_checked

def box9517_11_gram8 : Tree 12 := .split 0 0x0 5 6 (92663385251507) box9517_11_gram9 box9517_11_gram14
private theorem box9517_11_gram8_checked : box9517_11_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box9517_11_gram8_run box9517_11_gram8_left_eq box9517_11_gram8_right_eq box9517_11_gram9_checked box9517_11_gram14_checked

private def box9517_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram7_right.bind (run row9517Orientation.signs 10 0x8241824082b642b6b4968196b486968486b98694))).map Grid.toRows)
private def box9517_11_gram17_run0 : Option (Grid 12) := box9517_11_gram17_run0Rows.map Grid.ofRows
private theorem box9517_11_gram17_run0_eq : (box9517_11_gram7_right.bind (run row9517Orientation.signs 10 0x8241824082b642b6b4968196b486968486b98694)) = box9517_11_gram17_run0 := by decide +kernel

private theorem box9517_11_gram17_run : box9517_11_gram7_right.bind (run row9517Orientation.signs 10 0x8241824082b642b6b4968196b486968486b98694) = box9517_11_gram17_run0 :=
  box9517_11_gram17_run0_eq

def box9517_11_gram17 : Tree 12 := .close 10 0x8241824082b642b6b4968196b486968486b98694
private theorem box9517_11_gram17_checked : box9517_11_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box9517_11_gram17_run (by decide +kernel)

def box9517_11_gram7 : Tree 12 := .split 1 0xb265 6 9 (-74273345197499) box9517_11_gram8 box9517_11_gram17
private theorem box9517_11_gram7_checked : box9517_11_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_11_gram7_run box9517_11_gram7_left_eq box9517_11_gram7_right_eq box9517_11_gram8_checked box9517_11_gram17_checked

def box9517_11_gram5 : Tree 12 := .split 5 0x60848143869440314310 5 6 (70274246969371) box9517_11_gram6 box9517_11_gram7
private theorem box9517_11_gram5_checked : box9517_11_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_11_gram5_run box9517_11_gram5_left_eq box9517_11_gram5_right_eq box9517_11_gram6_checked box9517_11_gram7_checked

def box9517_11_gram1 : Tree 12 := .split 34 0x4031438021404310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310 6 9 (-118922601472235) box9517_11_gram2 box9517_11_gram5
private theorem box9517_11_gram1_checked : box9517_11_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_11_gram1_run box9517_11_gram1_left_eq box9517_11_gram1_right_eq box9517_11_gram2_checked box9517_11_gram5_checked

private def box9517_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_11_gram0_right.bind (run row9517Orientation.signs 29 0x431040b8b075b06240314380b26560848654b2547083605265714371756187414031438054a9b4874376a495a465746551645462403143804310))).map Grid.toRows)
private def box9517_11_gram18_run0 : Option (Grid 12) := box9517_11_gram18_run0Rows.map Grid.ofRows
private theorem box9517_11_gram18_run0_eq : (box9517_11_gram0_right.bind (run row9517Orientation.signs 29 0x431040b8b075b06240314380b26560848654b2547083605265714371756187414031438054a9b4874376a495a465746551645462403143804310)) = box9517_11_gram18_run0 := by decide +kernel

private theorem box9517_11_gram18_run : box9517_11_gram0_right.bind (run row9517Orientation.signs 29 0x431040b8b075b06240314380b26560848654b2547083605265714371756187414031438054a9b4874376a495a465746551645462403143804310) = box9517_11_gram18_run0 :=
  box9517_11_gram18_run0_eq

def box9517_11_gram18 : Tree 12 := .close 29 0x431040b8b075b06240314380b26560848654b2547083605265714371756187414031438054a9b4874376a495a465746551645462403143804310
private theorem box9517_11_gram18_checked : box9517_11_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_11_gram18_run (by decide +kernel)

def box9517_11_gram0 : Tree 12 := .split 6 0x40314380b49885b750424021 5 6 (115052523533644) box9517_11_gram1 box9517_11_gram18
private theorem box9517_11_gram0_checked : box9517_11_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_11_start = true :=
  Tree.checkToFrom_split_eq box9517_11_gram0_run box9517_11_gram0_left_eq box9517_11_gram0_right_eq box9517_11_gram1_checked box9517_11_gram18_checked

def box9517_11 : CoherenceTree 12 := .box box9517_11_gram0

theorem box9517_11_checked : box9517_11.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box9517_11_gram0)
    box9517_11_start_eq box9517_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
