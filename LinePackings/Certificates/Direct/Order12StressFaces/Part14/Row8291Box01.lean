module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box8291_1_start : Option (Grid 12) := box8291_1_startRows.map Grid.ofRows
private theorem box8291_1_start_eq : (some (angleStart row8291Pattern row8291Cuts (204157319045446, 204526754952379))) = box8291_1_start := by decide +kernel

private def box8291_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_start.bind (run row8291Orientation.signs 13 0x321087a9b4a854a892a682a6a864714343718341a04140212140))).map Grid.toRows)
private def box8291_1_gram0_run0 : Option (Grid 12) := box8291_1_gram0_run0Rows.map Grid.ofRows
private theorem box8291_1_gram0_run0_eq : (box8291_1_start.bind (run row8291Orientation.signs 13 0x321087a9b4a854a892a682a6a864714343718341a04140212140)) = box8291_1_gram0_run0 := by decide +kernel

private theorem box8291_1_gram0_run : box8291_1_start.bind (run row8291Orientation.signs 13 0x321087a9b4a854a892a682a6a864714343718341a04140212140) = box8291_1_gram0_run0 :=
  box8291_1_gram0_run0_eq

private def box8291_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram0_run0 0 0 0 6 (109603744591009) false).map Grid.toRows)
private def box8291_1_gram0_left : Option (Grid 12) := box8291_1_gram0_leftRows.map Grid.ofRows
private theorem box8291_1_gram0_left_eq : splitChild? row8291Orientation.signs box8291_1_gram0_run0 0 0 0 6 (109603744591009) false = box8291_1_gram0_left := by decide +kernel

private def box8291_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram0_run0 0 0 0 6 (109603744591009) true).map Grid.toRows)
private def box8291_1_gram0_right : Option (Grid 12) := box8291_1_gram0_rightRows.map Grid.ofRows
private theorem box8291_1_gram0_right_eq : splitChild? row8291Orientation.signs box8291_1_gram0_run0 0 0 0 6 (109603744591009) true = box8291_1_gram0_right := by decide +kernel

private theorem box8291_1_gram1_run : box8291_1_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_1_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_1_gram0_left

private def box8291_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram0_left 0 0 0 4 (77004252111439) false).map Grid.toRows)
private def box8291_1_gram1_left : Option (Grid 12) := box8291_1_gram1_leftRows.map Grid.ofRows
private theorem box8291_1_gram1_left_eq : splitChild? row8291Orientation.signs box8291_1_gram0_left 0 0 0 4 (77004252111439) false = box8291_1_gram1_left := by decide +kernel

private def box8291_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram0_left 0 0 0 4 (77004252111439) true).map Grid.toRows)
private def box8291_1_gram1_right : Option (Grid 12) := box8291_1_gram1_rightRows.map Grid.ofRows
private theorem box8291_1_gram1_right_eq : splitChild? row8291Orientation.signs box8291_1_gram0_left 0 0 0 4 (77004252111439) true = box8291_1_gram1_right := by decide +kernel

private def box8291_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram1_left.bind (run row8291Orientation.signs 6 0x703163419041804132404310))).map Grid.toRows)
private def box8291_1_gram2_run0 : Option (Grid 12) := box8291_1_gram2_run0Rows.map Grid.ofRows
private theorem box8291_1_gram2_run0_eq : (box8291_1_gram1_left.bind (run row8291Orientation.signs 6 0x703163419041804132404310)) = box8291_1_gram2_run0 := by decide +kernel

private theorem box8291_1_gram2_run : box8291_1_gram1_left.bind (run row8291Orientation.signs 6 0x703163419041804132404310) = box8291_1_gram2_run0 :=
  box8291_1_gram2_run0_eq

private def box8291_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram2_run0 0 0 0 6 (62142239410324) false).map Grid.toRows)
private def box8291_1_gram2_left : Option (Grid 12) := box8291_1_gram2_leftRows.map Grid.ofRows
private theorem box8291_1_gram2_left_eq : splitChild? row8291Orientation.signs box8291_1_gram2_run0 0 0 0 6 (62142239410324) false = box8291_1_gram2_left := by decide +kernel

private def box8291_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram2_run0 0 0 0 6 (62142239410324) true).map Grid.toRows)
private def box8291_1_gram2_right : Option (Grid 12) := box8291_1_gram2_rightRows.map Grid.ofRows
private theorem box8291_1_gram2_right_eq : splitChild? row8291Orientation.signs box8291_1_gram2_run0 0 0 0 6 (62142239410324) true = box8291_1_gram2_right := by decide +kernel

private def box8291_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram2_left.bind (run row8291Orientation.signs 5 0x40868064806260316320))).map Grid.toRows)
private def box8291_1_gram3_run0 : Option (Grid 12) := box8291_1_gram3_run0Rows.map Grid.ofRows
private theorem box8291_1_gram3_run0_eq : (box8291_1_gram2_left.bind (run row8291Orientation.signs 5 0x40868064806260316320)) = box8291_1_gram3_run0 := by decide +kernel

private theorem box8291_1_gram3_run : box8291_1_gram2_left.bind (run row8291Orientation.signs 5 0x40868064806260316320) = box8291_1_gram3_run0 :=
  box8291_1_gram3_run0_eq

def box8291_1_gram3 : Tree 12 := .close 5 0x40868064806260316320
private theorem box8291_1_gram3_checked : box8291_1_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_1_gram3_run (by decide +kernel)

private def box8291_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram2_right.bind (run row8291Orientation.signs 32 0x704343814081706181307130831070a683427691a06170314321a76071302130321060a883a670a621969286a36182a0a7602130a3206320321076a92196a286928676a482a0a74080a6a061a09880a6a096709690619084806480a68062))).map Grid.toRows)
private def box8291_1_gram4_run0 : Option (Grid 12) := box8291_1_gram4_run0Rows.map Grid.ofRows
private theorem box8291_1_gram4_run0_eq : (box8291_1_gram2_right.bind (run row8291Orientation.signs 32 0x704343814081706181307130831070a683427691a06170314321a76071302130321060a883a670a621969286a36182a0a7602130a3206320321076a92196a286928676a482a0a74080a6a061a09880a6a096709690619084806480a68062)) = box8291_1_gram4_run0 := by decide +kernel

private def box8291_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram4_run0.bind (run row8291Orientation.signs 15 0x704343814081706181307130831070a683427691a06170314321a7607130))).map Grid.toRows)
private def box8291_1_gram4_run32 : Option (Grid 12) := box8291_1_gram4_run32Rows.map Grid.ofRows
private theorem box8291_1_gram4_run32_eq : (box8291_1_gram4_run0.bind (run row8291Orientation.signs 15 0x704343814081706181307130831070a683427691a06170314321a7607130)) = box8291_1_gram4_run32 := by decide +kernel

private theorem box8291_1_gram4_run : box8291_1_gram2_right.bind (run row8291Orientation.signs 47 0x704343814081706181307130831070a683427691a06170314321a76071302130321060a883a670a621969286a36182a0a7602130a3206320321076a92196a286928676a482a0a74080a6a061a09880a6a096709690619084806480a68062) = box8291_1_gram4_run32 :=
  run_from_eq row8291Orientation.signs 32 15 0x704343814081706181307130831070a683427691a06170314321a76071302130321060a883a670a621969286a36182a0a7602130a3206320321076a92196a286928676a482a0a74080a6a061a09880a6a096709690619084806480a68062 box8291_1_gram4_run0_eq (box8291_1_gram4_run32_eq)

def box8291_1_gram4 : Tree 12 := .close 47 0x704343814081706181307130831070a683427691a06170314321a76071302130321060a883a670a621969286a36182a0a7602130a3206320321076a92196a286928676a482a0a74080a6a061a09880a6a096709690619084806480a68062
private theorem box8291_1_gram4_checked : box8291_1_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram4_run (by decide +kernel)

def box8291_1_gram2 : Tree 12 := .split 6 0x703163419041804132404310 0 6 (62142239410324) box8291_1_gram3 box8291_1_gram4
private theorem box8291_1_gram2_checked : box8291_1_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_1_gram2_run box8291_1_gram2_left_eq box8291_1_gram2_right_eq box8291_1_gram3_checked box8291_1_gram4_checked

private def box8291_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram1_right.bind (run row8291Orientation.signs 32 0xb2a5ba83b243a34083403240b487b38783a6a28640318790a34083406310431090a860a880a68296a086908690a460a470439261a3416341a04180417041403121404310))).map Grid.toRows)
private def box8291_1_gram5_run0 : Option (Grid 12) := box8291_1_gram5_run0Rows.map Grid.ofRows
private theorem box8291_1_gram5_run0_eq : (box8291_1_gram1_right.bind (run row8291Orientation.signs 32 0xb2a5ba83b243a34083403240b487b38783a6a28640318790a34083406310431090a860a880a68296a086908690a460a470439261a3416341a04180417041403121404310)) = box8291_1_gram5_run0 := by decide +kernel

private def box8291_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram5_run0.bind (run row8291Orientation.signs 2 0xb2a5ba83))).map Grid.toRows)
private def box8291_1_gram5_run32 : Option (Grid 12) := box8291_1_gram5_run32Rows.map Grid.ofRows
private theorem box8291_1_gram5_run32_eq : (box8291_1_gram5_run0.bind (run row8291Orientation.signs 2 0xb2a5ba83)) = box8291_1_gram5_run32 := by decide +kernel

private theorem box8291_1_gram5_run : box8291_1_gram1_right.bind (run row8291Orientation.signs 34 0xb2a5ba83b243a34083403240b487b38783a6a28640318790a34083406310431090a860a880a68296a086908690a460a470439261a3416341a04180417041403121404310) = box8291_1_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 2 0xb2a5ba83b243a34083403240b487b38783a6a28640318790a34083406310431090a860a880a68296a086908690a460a470439261a3416341a04180417041403121404310 box8291_1_gram5_run0_eq (box8291_1_gram5_run32_eq)

def box8291_1_gram5 : Tree 12 := .close 34 0xb2a5ba83b243a34083403240b487b38783a6a28640318790a34083406310431090a860a880a68296a086908690a460a470439261a3416341a04180417041403121404310
private theorem box8291_1_gram5_checked : box8291_1_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram5_run (by decide +kernel)

def box8291_1_gram1 : Tree 12 := .split 0 0x0 0 4 (77004252111439) box8291_1_gram2 box8291_1_gram5
private theorem box8291_1_gram1_checked : box8291_1_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_1_gram1_run box8291_1_gram1_left_eq box8291_1_gram1_right_eq box8291_1_gram2_checked box8291_1_gram5_checked

private def box8291_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram0_right.bind (run row8291Orientation.signs 2 0x50624061))).map Grid.toRows)
private def box8291_1_gram6_run0 : Option (Grid 12) := box8291_1_gram6_run0Rows.map Grid.ofRows
private theorem box8291_1_gram6_run0_eq : (box8291_1_gram0_right.bind (run row8291Orientation.signs 2 0x50624061)) = box8291_1_gram6_run0 := by decide +kernel

private theorem box8291_1_gram6_run : box8291_1_gram0_right.bind (run row8291Orientation.signs 2 0x50624061) = box8291_1_gram6_run0 :=
  box8291_1_gram6_run0_eq

private def box8291_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram6_run0 0 0 0 4 (75967611170904) false).map Grid.toRows)
private def box8291_1_gram6_left : Option (Grid 12) := box8291_1_gram6_leftRows.map Grid.ofRows
private theorem box8291_1_gram6_left_eq : splitChild? row8291Orientation.signs box8291_1_gram6_run0 0 0 0 4 (75967611170904) false = box8291_1_gram6_left := by decide +kernel

private def box8291_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram6_run0 0 0 0 4 (75967611170904) true).map Grid.toRows)
private def box8291_1_gram6_right : Option (Grid 12) := box8291_1_gram6_rightRows.map Grid.ofRows
private theorem box8291_1_gram6_right_eq : splitChild? row8291Orientation.signs box8291_1_gram6_run0 0 0 0 4 (75967611170904) true = box8291_1_gram6_right := by decide +kernel

private def box8291_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram6_left.bind (run row8291Orientation.signs 1 0x7031))).map Grid.toRows)
private def box8291_1_gram7_run0 : Option (Grid 12) := box8291_1_gram7_run0Rows.map Grid.ofRows
private theorem box8291_1_gram7_run0_eq : (box8291_1_gram6_left.bind (run row8291Orientation.signs 1 0x7031)) = box8291_1_gram7_run0 := by decide +kernel

private theorem box8291_1_gram7_run : box8291_1_gram6_left.bind (run row8291Orientation.signs 1 0x7031) = box8291_1_gram7_run0 :=
  box8291_1_gram7_run0_eq

private def box8291_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram7_run0 0 0 0 6 (157065249771694) false).map Grid.toRows)
private def box8291_1_gram7_left : Option (Grid 12) := box8291_1_gram7_leftRows.map Grid.ofRows
private theorem box8291_1_gram7_left_eq : splitChild? row8291Orientation.signs box8291_1_gram7_run0 0 0 0 6 (157065249771694) false = box8291_1_gram7_left := by decide +kernel

private def box8291_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram7_run0 0 0 0 6 (157065249771694) true).map Grid.toRows)
private def box8291_1_gram7_right : Option (Grid 12) := box8291_1_gram7_rightRows.map Grid.ofRows
private theorem box8291_1_gram7_right_eq : splitChild? row8291Orientation.signs box8291_1_gram7_run0 0 0 0 6 (157065249771694) true = box8291_1_gram7_right := by decide +kernel

private theorem box8291_1_gram8_run : box8291_1_gram7_left.bind (run row8291Orientation.signs 0 0x0) = box8291_1_gram7_left :=
  run_from_zero row8291Orientation.signs 0 box8291_1_gram7_left

private def box8291_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram7_left 0 0 0 4 (45324172700272) false).map Grid.toRows)
private def box8291_1_gram8_left : Option (Grid 12) := box8291_1_gram8_leftRows.map Grid.ofRows
private theorem box8291_1_gram8_left_eq : splitChild? row8291Orientation.signs box8291_1_gram7_left 0 0 0 4 (45324172700272) false = box8291_1_gram8_left := by decide +kernel

private def box8291_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram7_left 0 0 0 4 (45324172700272) true).map Grid.toRows)
private def box8291_1_gram8_right : Option (Grid 12) := box8291_1_gram8_rightRows.map Grid.ofRows
private theorem box8291_1_gram8_right_eq : splitChild? row8291Orientation.signs box8291_1_gram7_left 0 0 0 4 (45324172700272) true = box8291_1_gram8_right := by decide +kernel

private def box8291_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram8_left.bind (run row8291Orientation.signs 11 0xa2868296926192767642724072302130704332404310))).map Grid.toRows)
private def box8291_1_gram9_run0 : Option (Grid 12) := box8291_1_gram9_run0Rows.map Grid.ofRows
private theorem box8291_1_gram9_run0_eq : (box8291_1_gram8_left.bind (run row8291Orientation.signs 11 0xa2868296926192767642724072302130704332404310)) = box8291_1_gram9_run0 := by decide +kernel

private theorem box8291_1_gram9_run : box8291_1_gram8_left.bind (run row8291Orientation.signs 11 0xa2868296926192767642724072302130704332404310) = box8291_1_gram9_run0 :=
  box8291_1_gram9_run0_eq

private def box8291_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram9_run0 0 0 0 6 (133334497181351) false).map Grid.toRows)
private def box8291_1_gram9_left : Option (Grid 12) := box8291_1_gram9_leftRows.map Grid.ofRows
private theorem box8291_1_gram9_left_eq : splitChild? row8291Orientation.signs box8291_1_gram9_run0 0 0 0 6 (133334497181351) false = box8291_1_gram9_left := by decide +kernel

private def box8291_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram9_run0 0 0 0 6 (133334497181351) true).map Grid.toRows)
private def box8291_1_gram9_right : Option (Grid 12) := box8291_1_gram9_rightRows.map Grid.ofRows
private theorem box8291_1_gram9_right_eq : splitChild? row8291Orientation.signs box8291_1_gram9_run0 0 0 0 6 (133334497181351) true = box8291_1_gram9_right := by decide +kernel

private def box8291_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram9_left.bind (run row8291Orientation.signs 32 0x82b7b287b2a572a5b2737542b342726154a082a0ba80a760764032407230713087a9b098b08780a6a07642a590a4a0647064b07350a2b3427691a74087407130a09880a67096b2a59064806490628062))).map Grid.toRows)
private def box8291_1_gram10_run0 : Option (Grid 12) := box8291_1_gram10_run0Rows.map Grid.ofRows
private theorem box8291_1_gram10_run0_eq : (box8291_1_gram9_left.bind (run row8291Orientation.signs 32 0x82b7b287b2a572a5b2737542b342726154a082a0ba80a760764032407230713087a9b098b08780a6a07642a590a4a0647064b07350a2b3427691a74087407130a09880a67096b2a59064806490628062)) = box8291_1_gram10_run0 := by decide +kernel

private def box8291_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram10_run0.bind (run row8291Orientation.signs 8 0x82b7b287b2a572a5b2737542b3427261))).map Grid.toRows)
private def box8291_1_gram10_run32 : Option (Grid 12) := box8291_1_gram10_run32Rows.map Grid.ofRows
private theorem box8291_1_gram10_run32_eq : (box8291_1_gram10_run0.bind (run row8291Orientation.signs 8 0x82b7b287b2a572a5b2737542b3427261)) = box8291_1_gram10_run32 := by decide +kernel

private theorem box8291_1_gram10_run : box8291_1_gram9_left.bind (run row8291Orientation.signs 40 0x82b7b287b2a572a5b2737542b342726154a082a0ba80a760764032407230713087a9b098b08780a6a07642a590a4a0647064b07350a2b3427691a74087407130a09880a67096b2a59064806490628062) = box8291_1_gram10_run32 :=
  run_from_eq row8291Orientation.signs 32 8 0x82b7b287b2a572a5b2737542b342726154a082a0ba80a760764032407230713087a9b098b08780a6a07642a590a4a0647064b07350a2b3427691a74087407130a09880a67096b2a59064806490628062 box8291_1_gram10_run0_eq (box8291_1_gram10_run32_eq)

def box8291_1_gram10 : Tree 12 := .close 40 0x82b7b287b2a572a5b2737542b342726154a082a0ba80a760764032407230713087a9b098b08780a6a07642a590a4a0647064b07350a2b3427691a74087407130a09880a67096b2a59064806490628062
private theorem box8291_1_gram10_checked : box8291_1_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box8291_1_gram10_run (by decide +kernel)

private def box8291_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram9_right.bind (run row8291Orientation.signs 19 0xa28654a250a2a0988296a286b2a5908480629261214080a6829642a590a4a064a04292612140))).map Grid.toRows)
private def box8291_1_gram11_run0 : Option (Grid 12) := box8291_1_gram11_run0Rows.map Grid.ofRows
private theorem box8291_1_gram11_run0_eq : (box8291_1_gram9_right.bind (run row8291Orientation.signs 19 0xa28654a250a2a0988296a286b2a5908480629261214080a6829642a590a4a064a04292612140)) = box8291_1_gram11_run0 := by decide +kernel

private theorem box8291_1_gram11_run : box8291_1_gram9_right.bind (run row8291Orientation.signs 19 0xa28654a250a2a0988296a286b2a5908480629261214080a6829642a590a4a064a04292612140) = box8291_1_gram11_run0 :=
  box8291_1_gram11_run0_eq

private def box8291_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram11_run0 0 0 0 4 (30002453464956) false).map Grid.toRows)
private def box8291_1_gram11_left : Option (Grid 12) := box8291_1_gram11_leftRows.map Grid.ofRows
private theorem box8291_1_gram11_left_eq : splitChild? row8291Orientation.signs box8291_1_gram11_run0 0 0 0 4 (30002453464956) false = box8291_1_gram11_left := by decide +kernel

private def box8291_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram11_run0 0 0 0 4 (30002453464956) true).map Grid.toRows)
private def box8291_1_gram11_right : Option (Grid 12) := box8291_1_gram11_rightRows.map Grid.ofRows
private theorem box8291_1_gram11_right_eq : splitChild? row8291Orientation.signs box8291_1_gram11_run0 0 0 0 4 (30002453464956) true = box8291_1_gram11_right := by decide +kernel

private def box8291_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram11_left.bind (run row8291Orientation.signs 20 0x652065a850a885b7a076a06450a2769185a087407540713076a9a0987096906480647043a7924310))).map Grid.toRows)
private def box8291_1_gram12_run0 : Option (Grid 12) := box8291_1_gram12_run0Rows.map Grid.ofRows
private theorem box8291_1_gram12_run0_eq : (box8291_1_gram11_left.bind (run row8291Orientation.signs 20 0x652065a850a885b7a076a06450a2769185a087407540713076a9a0987096906480647043a7924310)) = box8291_1_gram12_run0 := by decide +kernel

private theorem box8291_1_gram12_run : box8291_1_gram11_left.bind (run row8291Orientation.signs 20 0x652065a850a885b7a076a06450a2769185a087407540713076a9a0987096906480647043a7924310) = box8291_1_gram12_run0 :=
  box8291_1_gram12_run0_eq

def box8291_1_gram12 : Tree 12 := .close 20 0x652065a850a885b7a076a06450a2769185a087407540713076a9a0987096906480647043a7924310
private theorem box8291_1_gram12_checked : box8291_1_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_1_gram12_run (by decide +kernel)

private def box8291_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram11_right.bind (run row8291Orientation.signs 22 0xa752a7407540724074205420a28672b5b2a542a582945074b243704350a2b3429261a0417540324021404310))).map Grid.toRows)
private def box8291_1_gram13_run0 : Option (Grid 12) := box8291_1_gram13_run0Rows.map Grid.ofRows
private theorem box8291_1_gram13_run0_eq : (box8291_1_gram11_right.bind (run row8291Orientation.signs 22 0xa752a7407540724074205420a28672b5b2a542a582945074b243704350a2b3429261a0417540324021404310)) = box8291_1_gram13_run0 := by decide +kernel

private theorem box8291_1_gram13_run : box8291_1_gram11_right.bind (run row8291Orientation.signs 22 0xa752a7407540724074205420a28672b5b2a542a582945074b243704350a2b3429261a0417540324021404310) = box8291_1_gram13_run0 :=
  box8291_1_gram13_run0_eq

def box8291_1_gram13 : Tree 12 := .close 22 0xa752a7407540724074205420a28672b5b2a542a582945074b243704350a2b3429261a0417540324021404310
private theorem box8291_1_gram13_checked : box8291_1_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram13_run (by decide +kernel)

def box8291_1_gram11 : Tree 12 := .split 19 0xa28654a250a2a0988296a286b2a5908480629261214080a6829642a590a4a064a04292612140 0 4 (30002453464956) box8291_1_gram12 box8291_1_gram13
private theorem box8291_1_gram11_checked : box8291_1_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box8291_1_gram11_run box8291_1_gram11_left_eq box8291_1_gram11_right_eq box8291_1_gram12_checked box8291_1_gram13_checked

def box8291_1_gram9 : Tree 12 := .split 11 0xa2868296926192767642724072302130704332404310 0 6 (133334497181351) box8291_1_gram10 box8291_1_gram11
private theorem box8291_1_gram9_checked : box8291_1_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_1_gram9_run box8291_1_gram9_left_eq box8291_1_gram9_right_eq box8291_1_gram10_checked box8291_1_gram11_checked

private def box8291_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram8_right.bind (run row8291Orientation.signs 28 0xa7527542743242707240542072b5b2a542a55074b24354a2b342a7807540b397a28682947043806293428291926172418041324021404310))).map Grid.toRows)
private def box8291_1_gram14_run0 : Option (Grid 12) := box8291_1_gram14_run0Rows.map Grid.ofRows
private theorem box8291_1_gram14_run0_eq : (box8291_1_gram8_right.bind (run row8291Orientation.signs 28 0xa7527542743242707240542072b5b2a542a55074b24354a2b342a7807540b397a28682947043806293428291926172418041324021404310)) = box8291_1_gram14_run0 := by decide +kernel

private theorem box8291_1_gram14_run : box8291_1_gram8_right.bind (run row8291Orientation.signs 28 0xa7527542743242707240542072b5b2a542a55074b24354a2b342a7807540b397a28682947043806293428291926172418041324021404310) = box8291_1_gram14_run0 :=
  box8291_1_gram14_run0_eq

def box8291_1_gram14 : Tree 12 := .close 28 0xa7527542743242707240542072b5b2a542a55074b24354a2b342a7807540b397a28682947043806293428291926172418041324021404310
private theorem box8291_1_gram14_checked : box8291_1_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram14_run (by decide +kernel)

def box8291_1_gram8 : Tree 12 := .split 0 0x0 0 4 (45324172700272) box8291_1_gram9 box8291_1_gram14
private theorem box8291_1_gram8_checked : box8291_1_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box8291_1_gram8_run box8291_1_gram8_left_eq box8291_1_gram8_right_eq box8291_1_gram9_checked box8291_1_gram14_checked

private def box8291_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram7_right.bind (run row8291Orientation.signs 5 0x92609084906280a6a064))).map Grid.toRows)
private def box8291_1_gram15_run0 : Option (Grid 12) := box8291_1_gram15_run0Rows.map Grid.ofRows
private theorem box8291_1_gram15_run0_eq : (box8291_1_gram7_right.bind (run row8291Orientation.signs 5 0x92609084906280a6a064)) = box8291_1_gram15_run0 := by decide +kernel

private theorem box8291_1_gram15_run : box8291_1_gram7_right.bind (run row8291Orientation.signs 5 0x92609084906280a6a064) = box8291_1_gram15_run0 :=
  box8291_1_gram15_run0_eq

private def box8291_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram15_run0 0 0 0 4 (45253156992230) false).map Grid.toRows)
private def box8291_1_gram15_left : Option (Grid 12) := box8291_1_gram15_leftRows.map Grid.ofRows
private theorem box8291_1_gram15_left_eq : splitChild? row8291Orientation.signs box8291_1_gram15_run0 0 0 0 4 (45253156992230) false = box8291_1_gram15_left := by decide +kernel

private def box8291_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram15_run0 0 0 0 4 (45253156992230) true).map Grid.toRows)
private def box8291_1_gram15_right : Option (Grid 12) := box8291_1_gram15_rightRows.map Grid.ofRows
private theorem box8291_1_gram15_right_eq : splitChild? row8291Orientation.signs box8291_1_gram15_run0 0 0 0 4 (45253156992230) true = box8291_1_gram15_right := by decide +kernel

private def box8291_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram15_left.bind (run row8291Orientation.signs 32 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321824032402130a28642a58240a2868094904292614321824032402140213042a5a2868240324042a5a28682408296809490629261723021307043324021404310))).map Grid.toRows)
private def box8291_1_gram16_run0 : Option (Grid 12) := box8291_1_gram16_run0Rows.map Grid.ofRows
private theorem box8291_1_gram16_run0_eq : (box8291_1_gram15_left.bind (run row8291Orientation.signs 32 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321824032402130a28642a58240a2868094904292614321824032402140213042a5a2868240324042a5a28682408296809490629261723021307043324021404310)) = box8291_1_gram16_run0 := by decide +kernel

private def box8291_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram16_run0.bind (run row8291Orientation.signs 32 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321))).map Grid.toRows)
private def box8291_1_gram16_run32 : Option (Grid 12) := box8291_1_gram16_run32Rows.map Grid.ofRows
private theorem box8291_1_gram16_run32_eq : (box8291_1_gram16_run0.bind (run row8291Orientation.signs 32 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321)) = box8291_1_gram16_run32 := by decide +kernel

private def box8291_1_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram16_run32.bind (run row8291Orientation.signs 13 0x87a9a098a28642a582948094704354a250a2a792904292614321))).map Grid.toRows)
private def box8291_1_gram16_run64 : Option (Grid 12) := box8291_1_gram16_run64Rows.map Grid.ofRows
private theorem box8291_1_gram16_run64_eq : (box8291_1_gram16_run32.bind (run row8291Orientation.signs 13 0x87a9a098a28642a582948094704354a250a2a792904292614321)) = box8291_1_gram16_run64 := by decide +kernel

private theorem box8291_1_gram16_run : box8291_1_gram15_left.bind (run row8291Orientation.signs 77 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321824032402130a28642a58240a2868094904292614321824032402140213042a5a2868240324042a5a28682408296809490629261723021307043324021404310) = box8291_1_gram16_run64 :=
  run_from_eq row8291Orientation.signs 32 45 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321824032402130a28642a58240a2868094904292614321824032402140213042a5a2868240324042a5a28682408296809490629261723021307043324021404310 box8291_1_gram16_run0_eq (run_from_eq row8291Orientation.signs 32 13 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321 box8291_1_gram16_run32_eq (box8291_1_gram16_run64_eq))

private def box8291_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram16_run64 0 0 0 6 (180591403871378) false).map Grid.toRows)
private def box8291_1_gram16_left : Option (Grid 12) := box8291_1_gram16_leftRows.map Grid.ofRows
private theorem box8291_1_gram16_left_eq : splitChild? row8291Orientation.signs box8291_1_gram16_run64 0 0 0 6 (180591403871378) false = box8291_1_gram16_left := by decide +kernel

private def box8291_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_1_gram16_run64 0 0 0 6 (180591403871378) true).map Grid.toRows)
private def box8291_1_gram16_right : Option (Grid 12) := box8291_1_gram16_rightRows.map Grid.ofRows
private theorem box8291_1_gram16_right_eq : splitChild? row8291Orientation.signs box8291_1_gram16_run64 0 0 0 6 (180591403871378) true = box8291_1_gram16_right := by decide +kernel

private def box8291_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram16_left.bind (run row8291Orientation.signs 28 0x985095a850a885b795a454a2506285a0754087a965a8a09885b7a28642a582945074704354a250a2a7928062904243217540824072402130))).map Grid.toRows)
private def box8291_1_gram17_run0 : Option (Grid 12) := box8291_1_gram17_run0Rows.map Grid.ofRows
private theorem box8291_1_gram17_run0_eq : (box8291_1_gram16_left.bind (run row8291Orientation.signs 28 0x985095a850a885b795a454a2506285a0754087a965a8a09885b7a28642a582945074704354a250a2a7928062904243217540824072402130)) = box8291_1_gram17_run0 := by decide +kernel

private theorem box8291_1_gram17_run : box8291_1_gram16_left.bind (run row8291Orientation.signs 28 0x985095a850a885b795a454a2506285a0754087a965a8a09885b7a28642a582945074704354a250a2a7928062904243217540824072402130) = box8291_1_gram17_run0 :=
  box8291_1_gram17_run0_eq

def box8291_1_gram17 : Tree 12 := .close 28 0x985095a850a885b795a454a2506285a0754087a965a8a09885b7a28642a582945074704354a250a2a7928062904243217540824072402130
private theorem box8291_1_gram17_checked : box8291_1_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box8291_1_gram17_run (by decide +kernel)

private def box8291_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram16_right.bind (run row8291Orientation.signs 1 0x6210))).map Grid.toRows)
private def box8291_1_gram18_run0 : Option (Grid 12) := box8291_1_gram18_run0Rows.map Grid.ofRows
private theorem box8291_1_gram18_run0_eq : (box8291_1_gram16_right.bind (run row8291Orientation.signs 1 0x6210)) = box8291_1_gram18_run0 := by decide +kernel

private theorem box8291_1_gram18_run : box8291_1_gram16_right.bind (run row8291Orientation.signs 1 0x6210) = box8291_1_gram18_run0 :=
  box8291_1_gram18_run0_eq

def box8291_1_gram18 : Tree 12 := .close 1 0x6210
private theorem box8291_1_gram18_checked : box8291_1_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram18_run (by decide +kernel)

def box8291_1_gram16 : Tree 12 := .split 77 0x87a9a098a28642a582948094704354a250a2a79290429261432182407240324021402130a098a28642a580947043904292614321824032402130a28642a580949042926143218240324021402130a28642a58094904292614321824032402130a28642a58240a2868094904292614321824032402140213042a5a2868240324042a5a28682408296809490629261723021307043324021404310 0 6 (180591403871378) box8291_1_gram17 box8291_1_gram18
private theorem box8291_1_gram16_checked : box8291_1_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box8291_1_gram16_run box8291_1_gram16_left_eq box8291_1_gram16_right_eq box8291_1_gram17_checked box8291_1_gram18_checked

private def box8291_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram15_right.bind (run row8291Orientation.signs 30 0x547374527542534254a042607540534072403240431060a8a098409880a650a48094a064704353629062506263426042926172416340324021404310))).map Grid.toRows)
private def box8291_1_gram19_run0 : Option (Grid 12) := box8291_1_gram19_run0Rows.map Grid.ofRows
private theorem box8291_1_gram19_run0_eq : (box8291_1_gram15_right.bind (run row8291Orientation.signs 30 0x547374527542534254a042607540534072403240431060a8a098409880a650a48094a064704353629062506263426042926172416340324021404310)) = box8291_1_gram19_run0 := by decide +kernel

private theorem box8291_1_gram19_run : box8291_1_gram15_right.bind (run row8291Orientation.signs 30 0x547374527542534254a042607540534072403240431060a8a098409880a650a48094a064704353629062506263426042926172416340324021404310) = box8291_1_gram19_run0 :=
  box8291_1_gram19_run0_eq

def box8291_1_gram19 : Tree 12 := .close 30 0x547374527542534254a042607540534072403240431060a8a098409880a650a48094a064704353629062506263426042926172416340324021404310
private theorem box8291_1_gram19_checked : box8291_1_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram19_run (by decide +kernel)

def box8291_1_gram15 : Tree 12 := .split 5 0x92609084906280a6a064 0 4 (45253156992230) box8291_1_gram16 box8291_1_gram19
private theorem box8291_1_gram15_checked : box8291_1_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box8291_1_gram15_run box8291_1_gram15_left_eq box8291_1_gram15_right_eq box8291_1_gram16_checked box8291_1_gram19_checked

def box8291_1_gram7 : Tree 12 := .split 1 0x7031 0 6 (157065249771694) box8291_1_gram8 box8291_1_gram15
private theorem box8291_1_gram7_checked : box8291_1_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box8291_1_gram7_run box8291_1_gram7_left_eq box8291_1_gram7_right_eq box8291_1_gram8_checked box8291_1_gram15_checked

private def box8291_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram6_right.bind (run row8291Orientation.signs 32 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387a286b2a542a590845074704354a250a28092926180414031879082907290834021404310a2868294809490847043906260429261a04180417041403121404310))).map Grid.toRows)
private def box8291_1_gram20_run0 : Option (Grid 12) := box8291_1_gram20_run0Rows.map Grid.ofRows
private theorem box8291_1_gram20_run0_eq : (box8291_1_gram6_right.bind (run row8291Orientation.signs 32 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387a286b2a542a590845074704354a250a28092926180414031879082907290834021404310a2868294809490847043906260429261a04180417041403121404310)) = box8291_1_gram20_run0 := by decide +kernel

private def box8291_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_1_gram20_run0.bind (run row8291Orientation.signs 19 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387))).map Grid.toRows)
private def box8291_1_gram20_run32 : Option (Grid 12) := box8291_1_gram20_run32Rows.map Grid.ofRows
private theorem box8291_1_gram20_run32_eq : (box8291_1_gram20_run0.bind (run row8291Orientation.signs 19 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387)) = box8291_1_gram20_run32 := by decide +kernel

private theorem box8291_1_gram20_run : box8291_1_gram6_right.bind (run row8291Orientation.signs 51 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387a286b2a542a590845074704354a250a28092926180414031879082907290834021404310a2868294809490847043906260429261a04180417041403121404310) = box8291_1_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 19 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387a286b2a542a590845074704354a250a28092926180414031879082907290834021404310a2868294809490847043906260429261a04180417041403121404310 box8291_1_gram20_run0_eq (box8291_1_gram20_run32_eq)

def box8291_1_gram20 : Tree 12 := .close 51 0x742074b872b882b772b5b2a542a58294b24372437043b34240318790754032404310b487b387a286b2a542a590845074704354a250a28092926180414031879082907290834021404310a2868294809490847043906260429261a04180417041403121404310
private theorem box8291_1_gram20_checked : box8291_1_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box8291_1_gram20_run (by decide +kernel)

def box8291_1_gram6 : Tree 12 := .split 2 0x50624061 0 4 (75967611170904) box8291_1_gram7 box8291_1_gram20
private theorem box8291_1_gram6_checked : box8291_1_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_1_gram6_run box8291_1_gram6_left_eq box8291_1_gram6_right_eq box8291_1_gram7_checked box8291_1_gram20_checked

def box8291_1_gram0 : Tree 12 := .split 13 0x321087a9b4a854a892a682a6a864714343718341a04140212140 0 6 (109603744591009) box8291_1_gram1 box8291_1_gram6
private theorem box8291_1_gram0_checked : box8291_1_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_1_start = true :=
  Tree.checkToFrom_split_eq box8291_1_gram0_run box8291_1_gram0_left_eq box8291_1_gram0_right_eq box8291_1_gram1_checked box8291_1_gram6_checked

def box8291_1 : CoherenceTree 12 := .box box8291_1_gram0

theorem box8291_1_checked : box8291_1.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box8291_1_gram0)
    box8291_1_start_eq box8291_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
