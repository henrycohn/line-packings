module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box13.Bounds

/-! # Gram checks for row 26376 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram28_right.bind (run row26376Orientation.signs 15 0xb16565b1b16565b13210b16565b15041b16565b1546161b5b16565b1ba81))).map Grid.toRows)
private def box26376_13_gram48_run0 : Option (Grid 12) := box26376_13_gram48_run0Rows.map Grid.ofRows
private theorem box26376_13_gram48_run0_eq : (box26376_13_gram28_right.bind (run row26376Orientation.signs 15 0xb16565b1b16565b13210b16565b15041b16565b1546161b5b16565b1ba81)) = box26376_13_gram48_run0 := by decide +kernel

private theorem box26376_13_gram48_run : box26376_13_gram28_right.bind (run row26376Orientation.signs 15 0xb16565b1b16565b13210b16565b15041b16565b1546161b5b16565b1ba81) = box26376_13_gram48_run0 :=
  box26376_13_gram48_run0_eq

private def box26376_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram48_run0 0 0 3 11 (-46822927659181) false).map Grid.toRows)
private def box26376_13_gram48_left : Option (Grid 12) := box26376_13_gram48_leftRows.map Grid.ofRows
private theorem box26376_13_gram48_left_eq : splitChild? row26376Orientation.signs box26376_13_gram48_run0 0 0 3 11 (-46822927659181) false = box26376_13_gram48_left := by decide +kernel

private def box26376_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram48_run0 0 0 3 11 (-46822927659181) true).map Grid.toRows)
private def box26376_13_gram48_right : Option (Grid 12) := box26376_13_gram48_rightRows.map Grid.ofRows
private theorem box26376_13_gram48_right_eq : splitChild? row26376Orientation.signs box26376_13_gram48_run0 0 0 3 11 (-46822927659181) true = box26376_13_gram48_right := by decide +kernel

private def box26376_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram48_left.bind (run row26376Orientation.signs 4 0xa395a9b3a3b853b1))).map Grid.toRows)
private def box26376_13_gram49_run0 : Option (Grid 12) := box26376_13_gram49_run0Rows.map Grid.ofRows
private theorem box26376_13_gram49_run0_eq : (box26376_13_gram48_left.bind (run row26376Orientation.signs 4 0xa395a9b3a3b853b1)) = box26376_13_gram49_run0 := by decide +kernel

private theorem box26376_13_gram49_run : box26376_13_gram48_left.bind (run row26376Orientation.signs 4 0xa395a9b3a3b853b1) = box26376_13_gram49_run0 :=
  box26376_13_gram49_run0_eq

private def box26376_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram49_run0 0 0 3 11 (-56393245437608) false).map Grid.toRows)
private def box26376_13_gram49_left : Option (Grid 12) := box26376_13_gram49_leftRows.map Grid.ofRows
private theorem box26376_13_gram49_left_eq : splitChild? row26376Orientation.signs box26376_13_gram49_run0 0 0 3 11 (-56393245437608) false = box26376_13_gram49_left := by decide +kernel

private def box26376_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram49_run0 0 0 3 11 (-56393245437608) true).map Grid.toRows)
private def box26376_13_gram49_right : Option (Grid 12) := box26376_13_gram49_rightRows.map Grid.ofRows
private theorem box26376_13_gram49_right_eq : splitChild? row26376Orientation.signs box26376_13_gram49_run0 0 0 3 11 (-56393245437608) true = box26376_13_gram49_right := by decide +kernel

private def box26376_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram49_left.bind (run row26376Orientation.signs 32 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b35293ba83ba5386b198418541325092a7a29791b5b9a598a5a395a9b381b3ba83814350b152612160a3b8a395a9b384b354b3ba83b953b043604363b153b1b431))).map Grid.toRows)
private def box26376_13_gram50_run0 : Option (Grid 12) := box26376_13_gram50_run0Rows.map Grid.ofRows
private theorem box26376_13_gram50_run0_eq : (box26376_13_gram49_left.bind (run row26376Orientation.signs 32 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b35293ba83ba5386b198418541325092a7a29791b5b9a598a5a395a9b381b3ba83814350b152612160a3b8a395a9b384b354b3ba83b953b043604363b153b1b431)) = box26376_13_gram50_run0 := by decide +kernel

private def box26376_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram50_run0.bind (run row26376Orientation.signs 32 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3))).map Grid.toRows)
private def box26376_13_gram50_run32 : Option (Grid 12) := box26376_13_gram50_run32Rows.map Grid.ofRows
private theorem box26376_13_gram50_run32_eq : (box26376_13_gram50_run0.bind (run row26376Orientation.signs 32 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3)) = box26376_13_gram50_run32 := by decide +kernel

private def box26376_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram50_run32.bind (run row26376Orientation.signs 32 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293))).map Grid.toRows)
private def box26376_13_gram50_run64 : Option (Grid 12) := box26376_13_gram50_run64Rows.map Grid.ofRows
private theorem box26376_13_gram50_run64_eq : (box26376_13_gram50_run32.bind (run row26376Orientation.signs 32 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293)) = box26376_13_gram50_run64 := by decide +kernel

private def box26376_13_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram50_run64.bind (run row26376Orientation.signs 8 0xba93ba83b94393a2a392a972a2612130))).map Grid.toRows)
private def box26376_13_gram50_run96 : Option (Grid 12) := box26376_13_gram50_run96Rows.map Grid.ofRows
private theorem box26376_13_gram50_run96_eq : (box26376_13_gram50_run64.bind (run row26376Orientation.signs 8 0xba93ba83b94393a2a392a972a2612130)) = box26376_13_gram50_run96 := by decide +kernel

private theorem box26376_13_gram50_run : box26376_13_gram49_left.bind (run row26376Orientation.signs 104 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b35293ba83ba5386b198418541325092a7a29791b5b9a598a5a395a9b381b3ba83814350b152612160a3b8a395a9b384b354b3ba83b953b043604363b153b1b431) = box26376_13_gram50_run96 :=
  run_from_eq row26376Orientation.signs 32 72 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b35293ba83ba5386b198418541325092a7a29791b5b9a598a5a395a9b381b3ba83814350b152612160a3b8a395a9b384b354b3ba83b953b043604363b153b1b431 box26376_13_gram50_run0_eq (run_from_eq row26376Orientation.signs 32 40 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b3 box26376_13_gram50_run32_eq (run_from_eq row26376Orientation.signs 32 8 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293 box26376_13_gram50_run64_eq (box26376_13_gram50_run96_eq)))

def box26376_13_gram50 : Tree 12 := .close 104 0xba93ba83b94393a2a392a972a26121303210a9b8a3b892a7a29721a6a6b5a19593b498b391b3ba83ba5392539143a2615261a6213250213091baa9b8a3b892a7a297a6b5a1b5b9a5a39593b498b35293ba83ba539253526132502130a9b8a3b893b892a7a297b9a5a39593b498b35293ba83ba539253a6813250a9b893b892a7a297b9a598a5a39593b4a9b398b385b35293ba83ba5386b198418541325092a7a29791b5b9a598a5a395a9b381b3ba83814350b152612160a3b8a395a9b384b354b3ba83b953b043604363b153b1b431
private theorem box26376_13_gram50_checked : box26376_13_gram50.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram50_run (by decide +kernel)

private def box26376_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram49_right.bind (run row26376Orientation.signs 12 0xba8352612160a395a9b3ba838143a395a9b384b353b1b431))).map Grid.toRows)
private def box26376_13_gram51_run0 : Option (Grid 12) := box26376_13_gram51_run0Rows.map Grid.ofRows
private theorem box26376_13_gram51_run0_eq : (box26376_13_gram49_right.bind (run row26376Orientation.signs 12 0xba8352612160a395a9b3ba838143a395a9b384b353b1b431)) = box26376_13_gram51_run0 := by decide +kernel

private theorem box26376_13_gram51_run : box26376_13_gram49_right.bind (run row26376Orientation.signs 12 0xba8352612160a395a9b3ba838143a395a9b384b353b1b431) = box26376_13_gram51_run0 :=
  box26376_13_gram51_run0_eq

private def box26376_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram51_run0 0 0 1 11 (119545991963256) false).map Grid.toRows)
private def box26376_13_gram51_left : Option (Grid 12) := box26376_13_gram51_leftRows.map Grid.ofRows
private theorem box26376_13_gram51_left_eq : splitChild? row26376Orientation.signs box26376_13_gram51_run0 0 0 1 11 (119545991963256) false = box26376_13_gram51_left := by decide +kernel

private def box26376_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram51_run0 0 0 1 11 (119545991963256) true).map Grid.toRows)
private def box26376_13_gram51_right : Option (Grid 12) := box26376_13_gram51_rightRows.map Grid.ofRows
private theorem box26376_13_gram51_right_eq : splitChild? row26376Orientation.signs box26376_13_gram51_run0 0 0 1 11 (119545991963256) true = box26376_13_gram51_right := by decide +kernel

private def box26376_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram51_left.bind (run row26376Orientation.signs 31 0xa062a0b1a681ba61a261a62121b0a6b8a297ba53925386b1ba81b2615261603121b0325092a7a1b5a0b5a395a9b381b3b95365b163b153b160b150b1b031))).map Grid.toRows)
private def box26376_13_gram52_run0 : Option (Grid 12) := box26376_13_gram52_run0Rows.map Grid.ofRows
private theorem box26376_13_gram52_run0_eq : (box26376_13_gram51_left.bind (run row26376Orientation.signs 31 0xa062a0b1a681ba61a261a62121b0a6b8a297ba53925386b1ba81b2615261603121b0325092a7a1b5a0b5a395a9b381b3b95365b163b153b160b150b1b031)) = box26376_13_gram52_run0 := by decide +kernel

private theorem box26376_13_gram52_run : box26376_13_gram51_left.bind (run row26376Orientation.signs 31 0xa062a0b1a681ba61a261a62121b0a6b8a297ba53925386b1ba81b2615261603121b0325092a7a1b5a0b5a395a9b381b3b95365b163b153b160b150b1b031) = box26376_13_gram52_run0 :=
  box26376_13_gram52_run0_eq

def box26376_13_gram52 : Tree 12 := .close 31 0xa062a0b1a681ba61a261a62121b0a6b8a297ba53925386b1ba81b2615261603121b0325092a7a1b5a0b5a395a9b381b3b95365b163b153b160b150b1b031
private theorem box26376_13_gram52_checked : box26376_13_gram52.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram52_run (by decide +kernel)

private def box26376_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram51_right.bind (run row26376Orientation.signs 32 0x312032a821a8a29782b6a1b5a39593b4a9b3ba53b953925386b153b1b2615261b43121b0325092a7a29761b5a395b16593b4a9b381b3b95365b153b150b1b431b031))).map Grid.toRows)
private def box26376_13_gram53_run0 : Option (Grid 12) := box26376_13_gram53_run0Rows.map Grid.ofRows
private theorem box26376_13_gram53_run0_eq : (box26376_13_gram51_right.bind (run row26376Orientation.signs 32 0x312032a821a8a29782b6a1b5a39593b4a9b3ba53b953925386b153b1b2615261b43121b0325092a7a29761b5a395b16593b4a9b381b3b95365b153b150b1b431b031)) = box26376_13_gram53_run0 := by decide +kernel

private def box26376_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram53_run0.bind (run row26376Orientation.signs 1 0x3120))).map Grid.toRows)
private def box26376_13_gram53_run32 : Option (Grid 12) := box26376_13_gram53_run32Rows.map Grid.ofRows
private theorem box26376_13_gram53_run32_eq : (box26376_13_gram53_run0.bind (run row26376Orientation.signs 1 0x3120)) = box26376_13_gram53_run32 := by decide +kernel

private theorem box26376_13_gram53_run : box26376_13_gram51_right.bind (run row26376Orientation.signs 33 0x312032a821a8a29782b6a1b5a39593b4a9b3ba53b953925386b153b1b2615261b43121b0325092a7a29761b5a395b16593b4a9b381b3b95365b153b150b1b431b031) = box26376_13_gram53_run32 :=
  run_from_eq row26376Orientation.signs 32 1 0x312032a821a8a29782b6a1b5a39593b4a9b3ba53b953925386b153b1b2615261b43121b0325092a7a29761b5a395b16593b4a9b381b3b95365b153b150b1b431b031 box26376_13_gram53_run0_eq (box26376_13_gram53_run32_eq)

def box26376_13_gram53 : Tree 12 := .close 33 0x312032a821a8a29782b6a1b5a39593b4a9b3ba53b953925386b153b1b2615261b43121b0325092a7a29761b5a395b16593b4a9b381b3b95365b153b150b1b431b031
private theorem box26376_13_gram53_checked : box26376_13_gram53.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram53_run (by decide +kernel)

def box26376_13_gram51 : Tree 12 := .split 12 0xba8352612160a395a9b3ba838143a395a9b384b353b1b431 1 11 (119545991963256) box26376_13_gram52 box26376_13_gram53
private theorem box26376_13_gram51_checked : box26376_13_gram51.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram51_run box26376_13_gram51_left_eq box26376_13_gram51_right_eq box26376_13_gram52_checked box26376_13_gram53_checked

def box26376_13_gram49 : Tree 12 := .split 4 0xa395a9b3a3b853b1 3 11 (-56393245437608) box26376_13_gram50 box26376_13_gram51
private theorem box26376_13_gram49_checked : box26376_13_gram49.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram49_run box26376_13_gram49_left_eq box26376_13_gram49_right_eq box26376_13_gram50_checked box26376_13_gram51_checked

private theorem box26376_13_gram54_run : box26376_13_gram48_right.bind (run row26376Orientation.signs 0 0x0) = box26376_13_gram48_right :=
  run_from_zero row26376Orientation.signs 0 box26376_13_gram48_right

private def box26376_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram48_right 0 0 3 11 (-37252609880755) false).map Grid.toRows)
private def box26376_13_gram54_left : Option (Grid 12) := box26376_13_gram54_leftRows.map Grid.ofRows
private theorem box26376_13_gram54_left_eq : splitChild? row26376Orientation.signs box26376_13_gram48_right 0 0 3 11 (-37252609880755) false = box26376_13_gram54_left := by decide +kernel

private def box26376_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram48_right 0 0 3 11 (-37252609880755) true).map Grid.toRows)
private def box26376_13_gram54_right : Option (Grid 12) := box26376_13_gram54_rightRows.map Grid.ofRows
private theorem box26376_13_gram54_right_eq : splitChild? row26376Orientation.signs box26376_13_gram48_right 0 0 3 11 (-37252609880755) true = box26376_13_gram54_right := by decide +kernel

private def box26376_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram54_left.bind (run row26376Orientation.signs 7 0x81b38143526121b084b3b431b031))).map Grid.toRows)
private def box26376_13_gram55_run0 : Option (Grid 12) := box26376_13_gram55_run0Rows.map Grid.ofRows
private theorem box26376_13_gram55_run0_eq : (box26376_13_gram54_left.bind (run row26376Orientation.signs 7 0x81b38143526121b084b3b431b031)) = box26376_13_gram55_run0 := by decide +kernel

private theorem box26376_13_gram55_run : box26376_13_gram54_left.bind (run row26376Orientation.signs 7 0x81b38143526121b084b3b431b031) = box26376_13_gram55_run0 :=
  box26376_13_gram55_run0_eq

private def box26376_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram55_run0 0 0 1 11 (119545991963256) false).map Grid.toRows)
private def box26376_13_gram55_left : Option (Grid 12) := box26376_13_gram55_leftRows.map Grid.ofRows
private theorem box26376_13_gram55_left_eq : splitChild? row26376Orientation.signs box26376_13_gram55_run0 0 0 1 11 (119545991963256) false = box26376_13_gram55_left := by decide +kernel

private def box26376_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram55_run0 0 0 1 11 (119545991963256) true).map Grid.toRows)
private def box26376_13_gram55_right : Option (Grid 12) := box26376_13_gram55_rightRows.map Grid.ofRows
private theorem box26376_13_gram55_right_eq : splitChild? row26376Orientation.signs box26376_13_gram55_run0 0 0 1 11 (119545991963256) true = box26376_13_gram55_right := by decide +kernel

private def box26376_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram55_left.bind (run row26376Orientation.signs 28 0x312032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0325082b6a3b581b3b95386b165b153b150b1ba81b261b03121b0))).map Grid.toRows)
private def box26376_13_gram56_run0 : Option (Grid 12) := box26376_13_gram56_run0Rows.map Grid.ofRows
private theorem box26376_13_gram56_run0_eq : (box26376_13_gram55_left.bind (run row26376Orientation.signs 28 0x312032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0325082b6a3b581b3b95386b165b153b150b1ba81b261b03121b0)) = box26376_13_gram56_run0 := by decide +kernel

private theorem box26376_13_gram56_run : box26376_13_gram55_left.bind (run row26376Orientation.signs 28 0x312032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0325082b6a3b581b3b95386b165b153b150b1ba81b261b03121b0) = box26376_13_gram56_run0 :=
  box26376_13_gram56_run0_eq

def box26376_13_gram56 : Tree 12 := .close 28 0x312032b921a892a7a29782b6a9b3925386b1ba81a281b2618261526121b0325082b6a3b581b3b95386b165b153b150b1ba81b261b03121b0
private theorem box26376_13_gram56_checked : box26376_13_gram56.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram55_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram56_run (by decide +kernel)

private def box26376_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram55_right.bind (run row26376Orientation.signs 27 0x312032a821a8a29782b6a39593b4a9b3b953925386b1ba81b2615261b43121b03250a3b8a1b561b5b16581b365b153b150b1ba81b031))).map Grid.toRows)
private def box26376_13_gram57_run0 : Option (Grid 12) := box26376_13_gram57_run0Rows.map Grid.ofRows
private theorem box26376_13_gram57_run0_eq : (box26376_13_gram55_right.bind (run row26376Orientation.signs 27 0x312032a821a8a29782b6a39593b4a9b3b953925386b1ba81b2615261b43121b03250a3b8a1b561b5b16581b365b153b150b1ba81b031)) = box26376_13_gram57_run0 := by decide +kernel

private theorem box26376_13_gram57_run : box26376_13_gram55_right.bind (run row26376Orientation.signs 27 0x312032a821a8a29782b6a39593b4a9b3b953925386b1ba81b2615261b43121b03250a3b8a1b561b5b16581b365b153b150b1ba81b031) = box26376_13_gram57_run0 :=
  box26376_13_gram57_run0_eq

def box26376_13_gram57 : Tree 12 := .close 27 0x312032a821a8a29782b6a39593b4a9b3b953925386b1ba81b2615261b43121b03250a3b8a1b561b5b16581b365b153b150b1ba81b031
private theorem box26376_13_gram57_checked : box26376_13_gram57.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram55_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram57_run (by decide +kernel)

def box26376_13_gram55 : Tree 12 := .split 7 0x81b38143526121b084b3b431b031 1 11 (119545991963256) box26376_13_gram56 box26376_13_gram57
private theorem box26376_13_gram55_checked : box26376_13_gram55.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box26376_13_gram55_run box26376_13_gram55_left_eq box26376_13_gram55_right_eq box26376_13_gram56_checked box26376_13_gram57_checked

private def box26376_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram54_right.bind (run row26376Orientation.signs 32 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b163b153b1b26121b0b261b431b03121b0b16565b363b153b1b26121b0b16565b391b3b953b26121b0a6b886b163b153b1b26121b0b26121b0a0b563b4b431b031))).map Grid.toRows)
private def box26376_13_gram58_run0 : Option (Grid 12) := box26376_13_gram58_run0Rows.map Grid.ofRows
private theorem box26376_13_gram58_run0_eq : (box26376_13_gram54_right.bind (run row26376Orientation.signs 32 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b163b153b1b26121b0b261b431b03121b0b16565b363b153b1b26121b0b16565b391b3b953b26121b0a6b886b163b153b1b26121b0b26121b0a0b563b4b431b031)) = box26376_13_gram58_run0 := by decide +kernel

private def box26376_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram58_run0.bind (run row26376Orientation.signs 22 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b1))).map Grid.toRows)
private def box26376_13_gram58_run32 : Option (Grid 12) := box26376_13_gram58_run32Rows.map Grid.ofRows
private theorem box26376_13_gram58_run32_eq : (box26376_13_gram58_run0.bind (run row26376Orientation.signs 22 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b1)) = box26376_13_gram58_run32 := by decide +kernel

private theorem box26376_13_gram58_run : box26376_13_gram54_right.bind (run row26376Orientation.signs 54 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b163b153b1b26121b0b261b431b03121b0b16565b363b153b1b26121b0b16565b391b3b953b26121b0a6b886b163b153b1b26121b0b26121b0a0b563b4b431b031) = box26376_13_gram58_run32 :=
  run_from_eq row26376Orientation.signs 32 22 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b163b153b1b26121b0b261b431b03121b0b16565b363b153b1b26121b0b16565b391b3b953b26121b0a6b886b163b153b1b26121b0b26121b0a0b563b4b431b031 box26376_13_gram58_run0_eq (box26376_13_gram58_run32_eq)

private def box26376_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram58_run32 0 0 1 11 (119473204782766) false).map Grid.toRows)
private def box26376_13_gram58_left : Option (Grid 12) := box26376_13_gram58_leftRows.map Grid.ofRows
private theorem box26376_13_gram58_left_eq : splitChild? row26376Orientation.signs box26376_13_gram58_run32 0 0 1 11 (119473204782766) false = box26376_13_gram58_left := by decide +kernel

private def box26376_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_13_gram58_run32 0 0 1 11 (119473204782766) true).map Grid.toRows)
private def box26376_13_gram58_right : Option (Grid 12) := box26376_13_gram58_rightRows.map Grid.ofRows
private theorem box26376_13_gram58_right_eq : splitChild? row26376Orientation.signs box26376_13_gram58_run32 0 0 1 11 (119473204782766) true = box26376_13_gram58_right := by decide +kernel

private def box26376_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram58_left.bind (run row26376Orientation.signs 32 0xa182816282a12130321032b921a892a7a29782b6a16592b3b9538143a9b1a681b261a261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210))).map Grid.toRows)
private def box26376_13_gram59_run0 : Option (Grid 12) := box26376_13_gram59_run0Rows.map Grid.ofRows
private theorem box26376_13_gram59_run0_eq : (box26376_13_gram58_left.bind (run row26376Orientation.signs 32 0xa182816282a12130321032b921a892a7a29782b6a16592b3b9538143a9b1a681b261a261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210)) = box26376_13_gram59_run0 := by decide +kernel

private def box26376_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram59_run0.bind (run row26376Orientation.signs 8 0xa182816282a12130321032b921a892a7))).map Grid.toRows)
private def box26376_13_gram59_run32 : Option (Grid 12) := box26376_13_gram59_run32Rows.map Grid.ofRows
private theorem box26376_13_gram59_run32_eq : (box26376_13_gram59_run0.bind (run row26376Orientation.signs 8 0xa182816282a12130321032b921a892a7)) = box26376_13_gram59_run32 := by decide +kernel

private theorem box26376_13_gram59_run : box26376_13_gram58_left.bind (run row26376Orientation.signs 40 0xa182816282a12130321032b921a892a7a29782b6a16592b3b9538143a9b1a681b261a261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210) = box26376_13_gram59_run32 :=
  run_from_eq row26376Orientation.signs 32 8 0xa182816282a12130321032b921a892a7a29782b6a16592b3b9538143a9b1a681b261a261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210 box26376_13_gram59_run0_eq (box26376_13_gram59_run32_eq)

def box26376_13_gram59 : Tree 12 := .close 40 0xa182816282a12130321032b921a892a7a29782b6a16592b3b9538143a9b1a681b261a261a62121b0321092a7a297a16593b465b384b392b391b3b953a9b163b153b1b261a261b431b031a62121b03210
private theorem box26376_13_gram59_checked : box26376_13_gram59.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box26376_13_gram59_run (by decide +kernel)

private def box26376_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram58_right.bind (run row26376Orientation.signs 32 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a16593b492b3b95381438043a9b165b163b153b1b461b261a261a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b186b165b153b1ba81b431b03121b0))).map Grid.toRows)
private def box26376_13_gram60_run0 : Option (Grid 12) := box26376_13_gram60_run0Rows.map Grid.ofRows
private theorem box26376_13_gram60_run0_eq : (box26376_13_gram58_right.bind (run row26376Orientation.signs 32 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a16593b492b3b95381438043a9b165b163b153b1b461b261a261a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b186b165b153b1ba81b431b03121b0)) = box26376_13_gram60_run0 := by decide +kernel

private def box26376_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_13_gram60_run0.bind (run row26376Orientation.signs 24 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a165))).map Grid.toRows)
private def box26376_13_gram60_run32 : Option (Grid 12) := box26376_13_gram60_run32Rows.map Grid.ofRows
private theorem box26376_13_gram60_run32_eq : (box26376_13_gram60_run0.bind (run row26376Orientation.signs 24 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a165)) = box26376_13_gram60_run32 := by decide +kernel

private theorem box26376_13_gram60_run : box26376_13_gram58_right.bind (run row26376Orientation.signs 56 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a16593b492b3b95381438043a9b165b163b153b1b461b261a261a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b186b165b153b1ba81b431b03121b0) = box26376_13_gram60_run32 :=
  run_from_eq row26376Orientation.signs 32 24 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a16593b492b3b95381438043a9b165b163b153b1b461b261a261a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b186b165b153b1ba81b431b03121b0 box26376_13_gram60_run0_eq (box26376_13_gram60_run32_eq)

def box26376_13_gram60 : Tree 12 := .close 56 0x9064965390a260a2a972a062a9b165b163b153b1ba81a681a281a0818261a0616031a62121b092a7a29782b6b165a16593b492b3b95381438043a9b165b163b153b1b461b261a261a62121b03210a297a1b561b5b16593b484b392b391b3b953a9b186b165b153b1ba81b431b03121b0
private theorem box26376_13_gram60_checked : box26376_13_gram60.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box26376_13_gram60_run (by decide +kernel)

def box26376_13_gram58 : Tree 12 := .split 54 0xa29792b3a681b26121b03210a1b586b1ba81b26121b08143b26121b0b261b03121b0b16565b384b3b953a9b163b153b1b26121b0b261b431b03121b0b16565b363b153b1b26121b0b16565b391b3b953b26121b0a6b886b163b153b1b26121b0b26121b0a0b563b4b431b031 1 11 (119473204782766) box26376_13_gram59 box26376_13_gram60
private theorem box26376_13_gram58_checked : box26376_13_gram58.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram58_run box26376_13_gram58_left_eq box26376_13_gram58_right_eq box26376_13_gram59_checked box26376_13_gram60_checked

def box26376_13_gram54 : Tree 12 := .split 0 0x0 3 11 (-37252609880755) box26376_13_gram55 box26376_13_gram58
private theorem box26376_13_gram54_checked : box26376_13_gram54.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram54_run box26376_13_gram54_left_eq box26376_13_gram54_right_eq box26376_13_gram55_checked box26376_13_gram58_checked

def box26376_13_gram48 : Tree 12 := .split 15 0xb16565b1b16565b13210b16565b15041b16565b1546161b5b16565b1ba81 3 11 (-46822927659181) box26376_13_gram49 box26376_13_gram54
theorem box26376_13_gram48_checked : box26376_13_gram48.checkToFrom row26376Orientation.signs (fun _ => false) box26376_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box26376_13_gram48_run box26376_13_gram48_left_eq box26376_13_gram48_right_eq box26376_13_gram49_checked box26376_13_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
