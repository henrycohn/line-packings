module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.Bounds

/-! # Gram checks for row 23817 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram15_right.bind (run row23817Orientation.signs 13 0x21303210426142515461a6412130321061522130321021303210))).map Grid.toRows)
private def box23817_14_gram43_run0 : Option (Grid 12) := box23817_14_gram43_run0Rows.map Grid.ofRows
private theorem box23817_14_gram43_run0_eq : (box23817_14_gram15_right.bind (run row23817Orientation.signs 13 0x21303210426142515461a6412130321061522130321021303210)) = box23817_14_gram43_run0 := by decide +kernel

private theorem box23817_14_gram43_run : box23817_14_gram15_right.bind (run row23817Orientation.signs 13 0x21303210426142515461a6412130321061522130321021303210) = box23817_14_gram43_run0 :=
  box23817_14_gram43_run0_eq

private def box23817_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram43_run0 0 0 0 7 (155139797216560) false).map Grid.toRows)
private def box23817_14_gram43_left : Option (Grid 12) := box23817_14_gram43_leftRows.map Grid.ofRows
private theorem box23817_14_gram43_left_eq : splitChild? row23817Orientation.signs box23817_14_gram43_run0 0 0 0 7 (155139797216560) false = box23817_14_gram43_left := by decide +kernel

private def box23817_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram43_run0 0 0 0 7 (155139797216560) true).map Grid.toRows)
private def box23817_14_gram43_right : Option (Grid 12) := box23817_14_gram43_rightRows.map Grid.ofRows
private theorem box23817_14_gram43_right_eq : splitChild? row23817Orientation.signs box23817_14_gram43_run0 0 0 0 7 (155139797216560) true = box23817_14_gram43_right := by decide +kernel

private def box23817_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram43_left.bind (run row23817Orientation.signs 1 0xa072))).map Grid.toRows)
private def box23817_14_gram44_run0 : Option (Grid 12) := box23817_14_gram44_run0Rows.map Grid.ofRows
private theorem box23817_14_gram44_run0_eq : (box23817_14_gram43_left.bind (run row23817Orientation.signs 1 0xa072)) = box23817_14_gram44_run0 := by decide +kernel

private theorem box23817_14_gram44_run : box23817_14_gram43_left.bind (run row23817Orientation.signs 1 0xa072) = box23817_14_gram44_run0 :=
  box23817_14_gram44_run0_eq

private def box23817_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram44_run0 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23817_14_gram44_left : Option (Grid 12) := box23817_14_gram44_leftRows.map Grid.ofRows
private theorem box23817_14_gram44_left_eq : splitChild? row23817Orientation.signs box23817_14_gram44_run0 0 0 1 2 (97816370442941) false = box23817_14_gram44_left := by decide +kernel

private def box23817_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram44_run0 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23817_14_gram44_right : Option (Grid 12) := box23817_14_gram44_rightRows.map Grid.ofRows
private theorem box23817_14_gram44_right_eq : splitChild? row23817Orientation.signs box23817_14_gram44_run0 0 0 1 2 (97816370442941) true = box23817_14_gram44_right := by decide +kernel

private def box23817_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram44_left.bind (run row23817Orientation.signs 32 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a54194a0a690a076a690a076a641432194a7a17642617451a6417621642164b0a1769753b06261526052753271324251405182317621542173215321502171203210))).map Grid.toRows)
private def box23817_14_gram45_run0 : Option (Grid 12) := box23817_14_gram45_run0Rows.map Grid.ofRows
private theorem box23817_14_gram45_run0_eq : (box23817_14_gram44_left.bind (run row23817Orientation.signs 32 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a54194a0a690a076a690a076a641432194a7a17642617451a6417621642164b0a1769753b06261526052753271324251405182317621542173215321502171203210)) = box23817_14_gram45_run0 := by decide +kernel

private def box23817_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram45_run0.bind (run row23817Orientation.signs 32 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a541))).map Grid.toRows)
private def box23817_14_gram45_run32 : Option (Grid 12) := box23817_14_gram45_run32Rows.map Grid.ofRows
private theorem box23817_14_gram45_run32_eq : (box23817_14_gram45_run0.bind (run row23817Orientation.signs 32 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a541)) = box23817_14_gram45_run32 := by decide +kernel

private def box23817_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram45_run32.bind (run row23817Orientation.signs 17 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a076))).map Grid.toRows)
private def box23817_14_gram45_run64 : Option (Grid 12) := box23817_14_gram45_run64Rows.map Grid.ofRows
private theorem box23817_14_gram45_run64_eq : (box23817_14_gram45_run32.bind (run row23817Orientation.signs 17 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a076)) = box23817_14_gram45_run64 := by decide +kernel

private theorem box23817_14_gram45_run : box23817_14_gram44_left.bind (run row23817Orientation.signs 81 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a54194a0a690a076a690a076a641432194a7a17642617451a6417621642164b0a1769753b06261526052753271324251405182317621542173215321502171203210) = box23817_14_gram45_run64 :=
  run_from_eq row23817Orientation.signs 32 49 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a54194a0a690a076a690a076a641432194a7a17642617451a6417621642164b0a1769753b06261526052753271324251405182317621542173215321502171203210 box23817_14_gram45_run0_eq (run_from_eq row23817Orientation.signs 32 17 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a541 box23817_14_gram45_run32_eq (box23817_14_gram45_run64_eq))

def box23817_14_gram45 : Tree 12 := .close 81 0x21b8b2969265b9649264b1649543b94254324261432194a064a0a69094609576a07697a5a675924390434261a0614061a541432194a064a0a690a6409576a176a07697a5a67590434261a0614061a54194a064a0a690a576a176a0769043a061a54194a0a690a076a690a076a641432194a7a17642617451a6417621642164b0a1769753b06261526052753271324251405182317621542173215321502171203210
private theorem box23817_14_gram45_checked : box23817_14_gram45.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram45_run (by decide +kernel)

private def box23817_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram44_right.bind (run row23817Orientation.signs 13 0x7310738571325371321073857532853173215321213071203210))).map Grid.toRows)
private def box23817_14_gram46_run0 : Option (Grid 12) := box23817_14_gram46_run0Rows.map Grid.ofRows
private theorem box23817_14_gram46_run0_eq : (box23817_14_gram44_right.bind (run row23817Orientation.signs 13 0x7310738571325371321073857532853173215321213071203210)) = box23817_14_gram46_run0 := by decide +kernel

private theorem box23817_14_gram46_run : box23817_14_gram44_right.bind (run row23817Orientation.signs 13 0x7310738571325371321073857532853173215321213071203210) = box23817_14_gram46_run0 :=
  box23817_14_gram46_run0_eq

def box23817_14_gram46 : Tree 12 := .close 13 0x7310738571325371321073857532853173215321213071203210
private theorem box23817_14_gram46_checked : box23817_14_gram46.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box23817_14_gram46_run (by decide +kernel)

def box23817_14_gram44 : Tree 12 := .split 1 0xa072 1 2 (97816370442941) box23817_14_gram45 box23817_14_gram46
private theorem box23817_14_gram44_checked : box23817_14_gram44.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram44_run box23817_14_gram44_left_eq box23817_14_gram44_right_eq box23817_14_gram45_checked box23817_14_gram46_checked

private theorem box23817_14_gram47_run : box23817_14_gram43_right.bind (run row23817Orientation.signs 0 0x0) = box23817_14_gram43_right :=
  run_from_zero row23817Orientation.signs 0 box23817_14_gram43_right

private def box23817_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram43_right 0 0 1 2 (97816370442941) false).map Grid.toRows)
private def box23817_14_gram47_left : Option (Grid 12) := box23817_14_gram47_leftRows.map Grid.ofRows
private theorem box23817_14_gram47_left_eq : splitChild? row23817Orientation.signs box23817_14_gram43_right 0 0 1 2 (97816370442941) false = box23817_14_gram47_left := by decide +kernel

private def box23817_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram43_right 0 0 1 2 (97816370442941) true).map Grid.toRows)
private def box23817_14_gram47_right : Option (Grid 12) := box23817_14_gram47_rightRows.map Grid.ofRows
private theorem box23817_14_gram47_right_eq : splitChild? row23817Orientation.signs box23817_14_gram43_right 0 0 1 2 (97816370442941) true = box23817_14_gram47_right := by decide +kernel

private def box23817_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram47_left.bind (run row23817Orientation.signs 20 0xa641a176a641a176a6414321a1764261a6417621642164b0b0626152605242514051542150217120))).map Grid.toRows)
private def box23817_14_gram48_run0 : Option (Grid 12) := box23817_14_gram48_run0Rows.map Grid.ofRows
private theorem box23817_14_gram48_run0_eq : (box23817_14_gram47_left.bind (run row23817Orientation.signs 20 0xa641a176a641a176a6414321a1764261a6417621642164b0b0626152605242514051542150217120)) = box23817_14_gram48_run0 := by decide +kernel

private theorem box23817_14_gram48_run : box23817_14_gram47_left.bind (run row23817Orientation.signs 20 0xa641a176a641a176a6414321a1764261a6417621642164b0b0626152605242514051542150217120) = box23817_14_gram48_run0 :=
  box23817_14_gram48_run0_eq

private def box23817_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram48_run0 0 0 0 7 (164171401304217) false).map Grid.toRows)
private def box23817_14_gram48_left : Option (Grid 12) := box23817_14_gram48_leftRows.map Grid.ofRows
private theorem box23817_14_gram48_left_eq : splitChild? row23817Orientation.signs box23817_14_gram48_run0 0 0 0 7 (164171401304217) false = box23817_14_gram48_left := by decide +kernel

private def box23817_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram48_run0 0 0 0 7 (164171401304217) true).map Grid.toRows)
private def box23817_14_gram48_right : Option (Grid 12) := box23817_14_gram48_rightRows.map Grid.ofRows
private theorem box23817_14_gram48_right_eq : splitChild? row23817Orientation.signs box23817_14_gram48_run0 0 0 0 7 (164171401304217) true = box23817_14_gram48_right := by decide +kernel

private def box23817_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram48_left.bind (run row23817Orientation.signs 32 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a176a0769043432194a0a690a0769043426194a064a0a690a076a690a076a690a0767532a071762173217120))).map Grid.toRows)
private def box23817_14_gram49_run0 : Option (Grid 12) := box23817_14_gram49_run0Rows.map Grid.ofRows
private theorem box23817_14_gram49_run0_eq : (box23817_14_gram48_left.bind (run row23817Orientation.signs 32 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a176a0769043432194a0a690a0769043426194a064a0a690a076a690a076a690a0767532a071762173217120)) = box23817_14_gram49_run0 := by decide +kernel

private def box23817_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram49_run0.bind (run row23817Orientation.signs 26 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0))).map Grid.toRows)
private def box23817_14_gram49_run32 : Option (Grid 12) := box23817_14_gram49_run32Rows.map Grid.ofRows
private theorem box23817_14_gram49_run32_eq : (box23817_14_gram49_run0.bind (run row23817Orientation.signs 26 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0)) = box23817_14_gram49_run32 := by decide +kernel

private theorem box23817_14_gram49_run : box23817_14_gram48_left.bind (run row23817Orientation.signs 58 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a176a0769043432194a0a690a0769043426194a064a0a690a076a690a076a690a0767532a071762173217120) = box23817_14_gram49_run32 :=
  run_from_eq row23817Orientation.signs 32 26 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a176a0769043432194a0a690a0769043426194a064a0a690a076a690a076a690a0767532a071762173217120 box23817_14_gram49_run0_eq (box23817_14_gram49_run32_eq)

def box23817_14_gram49 : Tree 12 := .close 58 0xa064a061406164a0a690a176a07676a59043a0614061a541432194a064a0a690a640a176a07690434261a0614061432194a064a0a690a640a07690434261a061406194a064a0a690a176a0769043432194a0a690a0769043426194a064a0a690a076a690a076a690a0767532a071762173217120
private theorem box23817_14_gram49_checked : box23817_14_gram49.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram49_run (by decide +kernel)

private def box23817_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram48_right.bind (run row23817Orientation.signs 32 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a076904342614061432194a064a0a690a0769043426194a064a0a690a0769043867194a0a690a076a690a076a690a076a690a076a07176217120))).map Grid.toRows)
private def box23817_14_gram50_run0 : Option (Grid 12) := box23817_14_gram50_run0Rows.map Grid.ofRows
private theorem box23817_14_gram50_run0_eq : (box23817_14_gram48_right.bind (run row23817Orientation.signs 32 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a076904342614061432194a064a0a690a0769043426194a064a0a690a0769043867194a0a690a076a690a076a690a076a690a076a07176217120)) = box23817_14_gram50_run0 := by decide +kernel

private def box23817_14_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram50_run0.bind (run row23817Orientation.signs 32 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a0769043426140614321))).map Grid.toRows)
private def box23817_14_gram50_run32 : Option (Grid 12) := box23817_14_gram50_run32Rows.map Grid.ofRows
private theorem box23817_14_gram50_run32_eq : (box23817_14_gram50_run0.bind (run row23817Orientation.signs 32 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a0769043426140614321)) = box23817_14_gram50_run32 := by decide +kernel

private def box23817_14_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram50_run32.bind (run row23817Orientation.signs 16 0xa176a076b164924390434261a0614061432194a0a69064909460a640a0769043))).map Grid.toRows)
private def box23817_14_gram50_run64 : Option (Grid 12) := box23817_14_gram50_run64Rows.map Grid.ofRows
private theorem box23817_14_gram50_run64_eq : (box23817_14_gram50_run32.bind (run row23817Orientation.signs 16 0xa176a076b164924390434261a0614061432194a0a69064909460a640a0769043)) = box23817_14_gram50_run64 := by decide +kernel

private theorem box23817_14_gram50_run : box23817_14_gram48_right.bind (run row23817Orientation.signs 80 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a076904342614061432194a064a0a690a0769043426194a064a0a690a0769043867194a0a690a076a690a076a690a076a690a076a07176217120) = box23817_14_gram50_run64 :=
  run_from_eq row23817Orientation.signs 32 48 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a076904342614061432194a064a0a690a0769043426194a064a0a690a0769043867194a0a690a076a690a076a690a076a690a076a07176217120 box23817_14_gram50_run0_eq (run_from_eq row23817Orientation.signs 32 16 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a0769043426140614321 box23817_14_gram50_run32_eq (box23817_14_gram50_run64_eq))

private def box23817_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram50_run64 0 0 1 2 (93212966327414) false).map Grid.toRows)
private def box23817_14_gram50_left : Option (Grid 12) := box23817_14_gram50_leftRows.map Grid.ofRows
private theorem box23817_14_gram50_left_eq : splitChild? row23817Orientation.signs box23817_14_gram50_run64 0 0 1 2 (93212966327414) false = box23817_14_gram50_left := by decide +kernel

private def box23817_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram50_run64 0 0 1 2 (93212966327414) true).map Grid.toRows)
private def box23817_14_gram50_right : Option (Grid 12) := box23817_14_gram50_rightRows.map Grid.ofRows
private theorem box23817_14_gram50_right_eq : splitChild? row23817Orientation.signs box23817_14_gram50_run64 0 0 1 2 (93212966327414) true = box23817_14_gram50_right := by decide +kernel

private def box23817_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram50_left.bind (run row23817Orientation.signs 24 0x60b46493b0839453b382956263526052b34282b18271b2614261806140614251405153214321502194a0649071203210))).map Grid.toRows)
private def box23817_14_gram51_run0 : Option (Grid 12) := box23817_14_gram51_run0Rows.map Grid.ofRows
private theorem box23817_14_gram51_run0_eq : (box23817_14_gram50_left.bind (run row23817Orientation.signs 24 0x60b46493b0839453b382956263526052b34282b18271b2614261806140614251405153214321502194a0649071203210)) = box23817_14_gram51_run0 := by decide +kernel

private theorem box23817_14_gram51_run : box23817_14_gram50_left.bind (run row23817Orientation.signs 24 0x60b46493b0839453b382956263526052b34282b18271b2614261806140614251405153214321502194a0649071203210) = box23817_14_gram51_run0 :=
  box23817_14_gram51_run0_eq

def box23817_14_gram51 : Tree 12 := .close 24 0x60b46493b0839453b382956263526052b34282b18271b2614261806140614251405153214321502194a0649071203210
private theorem box23817_14_gram51_checked : box23817_14_gram51.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram51_run (by decide +kernel)

private def box23817_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram50_right.bind (run row23817Orientation.signs 19 0xa064649394539562635260525432a06140614051642153214321502194a0a6906490a6403210))).map Grid.toRows)
private def box23817_14_gram52_run0 : Option (Grid 12) := box23817_14_gram52_run0Rows.map Grid.ofRows
private theorem box23817_14_gram52_run0_eq : (box23817_14_gram50_right.bind (run row23817Orientation.signs 19 0xa064649394539562635260525432a06140614051642153214321502194a0a6906490a6403210)) = box23817_14_gram52_run0 := by decide +kernel

private theorem box23817_14_gram52_run : box23817_14_gram50_right.bind (run row23817Orientation.signs 19 0xa064649394539562635260525432a06140614051642153214321502194a0a6906490a6403210) = box23817_14_gram52_run0 :=
  box23817_14_gram52_run0_eq

def box23817_14_gram52 : Tree 12 := .close 19 0xa064649394539562635260525432a06140614051642153214321502194a0a6906490a6403210
private theorem box23817_14_gram52_checked : box23817_14_gram52.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box23817_14_gram52_run (by decide +kernel)

def box23817_14_gram50 : Tree 12 := .split 80 0xa176a076b164924390434261a0614061432194a0a69064909460a640a07690434261a0614061432194a064a0a690a640a176a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a640a076904342614061432194a064a0a690a076904342614061432194a064a0a690a0769043426194a064a0a690a0769043867194a0a690a076a690a076a690a076a690a076a07176217120 1 2 (93212966327414) box23817_14_gram51 box23817_14_gram52
private theorem box23817_14_gram50_checked : box23817_14_gram50.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram50_run box23817_14_gram50_left_eq box23817_14_gram50_right_eq box23817_14_gram51_checked box23817_14_gram52_checked

def box23817_14_gram48 : Tree 12 := .split 20 0xa641a176a641a176a6414321a1764261a6417621642164b0b0626152605242514051542150217120 0 7 (164171401304217) box23817_14_gram49 box23817_14_gram50
private theorem box23817_14_gram48_checked : box23817_14_gram48.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram48_run box23817_14_gram48_left_eq box23817_14_gram48_right_eq box23817_14_gram49_checked box23817_14_gram50_checked

private def box23817_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram47_right.bind (run row23817Orientation.signs 32 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b06261526052753271324061a6418531762153214321502164b0213071203210a1767385b062615260527532713242614251405185317621732153215021213071203210))).map Grid.toRows)
private def box23817_14_gram53_run0 : Option (Grid 12) := box23817_14_gram53_run0Rows.map Grid.ofRows
private theorem box23817_14_gram53_run0_eq : (box23817_14_gram47_right.bind (run row23817Orientation.signs 32 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b06261526052753271324061a6418531762153214321502164b0213071203210a1767385b062615260527532713242614251405185317621732153215021213071203210)) = box23817_14_gram53_run0 := by decide +kernel

private def box23817_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram53_run0.bind (run row23817Orientation.signs 32 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b0626152))).map Grid.toRows)
private def box23817_14_gram53_run32 : Option (Grid 12) := box23817_14_gram53_run32Rows.map Grid.ofRows
private theorem box23817_14_gram53_run32_eq : (box23817_14_gram53_run0.bind (run row23817Orientation.signs 32 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b0626152)) = box23817_14_gram53_run32 := by decide +kernel

private def box23817_14_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram53_run32.bind (run row23817Orientation.signs 29 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043))).map Grid.toRows)
private def box23817_14_gram53_run64 : Option (Grid 12) := box23817_14_gram53_run64Rows.map Grid.ofRows
private theorem box23817_14_gram53_run64_eq : (box23817_14_gram53_run32.bind (run row23817Orientation.signs 29 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043)) = box23817_14_gram53_run64 := by decide +kernel

private theorem box23817_14_gram53_run : box23817_14_gram47_right.bind (run row23817Orientation.signs 93 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b06261526052753271324061a6418531762153214321502164b0213071203210a1767385b062615260527532713242614251405185317621732153215021213071203210) = box23817_14_gram53_run64 :=
  run_from_eq row23817Orientation.signs 32 61 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b06261526052753271324061a6418531762153214321502164b0213071203210a1767385b062615260527532713242614251405185317621732153215021213071203210 box23817_14_gram53_run0_eq (run_from_eq row23817Orientation.signs 32 29 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b0626152 box23817_14_gram53_run32_eq (box23817_14_gram53_run64_eq))

def box23817_14_gram53 : Tree 12 := .close 93 0xa064649360524361a06140616421502194a064a0a6909460a64021303210a096a176a0769043635261524061425194a064a0a690a640a0769043762164215321432194a0a690a640213071203210a0766152605271324261406142514051762164215421502164b0a690213071203210a0767385a043b06261526052753271324061a6418531762153214321502164b0213071203210a1767385b062615260527532713242614251405185317621732153215021213071203210
private theorem box23817_14_gram53_checked : box23817_14_gram53.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box23817_14_gram53_run (by decide +kernel)

def box23817_14_gram47 : Tree 12 := .split 0 0x0 1 2 (97816370442941) box23817_14_gram48 box23817_14_gram53
private theorem box23817_14_gram47_checked : box23817_14_gram47.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram47_run box23817_14_gram47_left_eq box23817_14_gram47_right_eq box23817_14_gram48_checked box23817_14_gram53_checked

def box23817_14_gram43 : Tree 12 := .split 13 0x21303210426142515461a6412130321061522130321021303210 0 7 (155139797216560) box23817_14_gram44 box23817_14_gram47
theorem box23817_14_gram43_checked : box23817_14_gram43.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram43_run box23817_14_gram43_left_eq box23817_14_gram43_right_eq box23817_14_gram44_checked box23817_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
