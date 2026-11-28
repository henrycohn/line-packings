module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Box10.Bounds

/-! # Gram checks for row 17479 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17479_10_gram1_run : box17479_10_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_10_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_10_gram0_left

private def box17479_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram0_left 0 0 0 5 (115619683091268) false).map Grid.toRows)
private def box17479_10_gram1_left : Option (Grid 12) := box17479_10_gram1_leftRows.map Grid.ofRows
private theorem box17479_10_gram1_left_eq : splitChild? row17479Orientation.signs box17479_10_gram0_left 0 0 0 5 (115619683091268) false = box17479_10_gram1_left := by decide +kernel

private def box17479_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram0_left 0 0 0 5 (115619683091268) true).map Grid.toRows)
private def box17479_10_gram1_right : Option (Grid 12) := box17479_10_gram1_rightRows.map Grid.ofRows
private theorem box17479_10_gram1_right_eq : splitChild? row17479Orientation.signs box17479_10_gram0_left 0 0 0 5 (115619683091268) true = box17479_10_gram1_right := by decide +kernel

private theorem box17479_10_gram2_run : box17479_10_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_10_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_10_gram1_left

private def box17479_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram1_left 0 0 1 5 (73411554828950) false).map Grid.toRows)
private def box17479_10_gram2_left : Option (Grid 12) := box17479_10_gram2_leftRows.map Grid.ofRows
private theorem box17479_10_gram2_left_eq : splitChild? row17479Orientation.signs box17479_10_gram1_left 0 0 1 5 (73411554828950) false = box17479_10_gram2_left := by decide +kernel

private def box17479_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram1_left 0 0 1 5 (73411554828950) true).map Grid.toRows)
private def box17479_10_gram2_right : Option (Grid 12) := box17479_10_gram2_rightRows.map Grid.ofRows
private theorem box17479_10_gram2_right_eq : splitChild? row17479Orientation.signs box17479_10_gram1_left 0 0 1 5 (73411554828950) true = box17479_10_gram2_right := by decide +kernel

private def box17479_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram2_left.bind (run row17479Orientation.signs 17 0xa690a65060a9a051a650a5b4a1b4ba51a051b541a041a1b551b4b154b581ba51b541))).map Grid.toRows)
private def box17479_10_gram3_run0 : Option (Grid 12) := box17479_10_gram3_run0Rows.map Grid.ofRows
private theorem box17479_10_gram3_run0_eq : (box17479_10_gram2_left.bind (run row17479Orientation.signs 17 0xa690a65060a9a051a650a5b4a1b4ba51a051b541a041a1b551b4b154b581ba51b541)) = box17479_10_gram3_run0 := by decide +kernel

private theorem box17479_10_gram3_run : box17479_10_gram2_left.bind (run row17479Orientation.signs 17 0xa690a65060a9a051a650a5b4a1b4ba51a051b541a041a1b551b4b154b581ba51b541) = box17479_10_gram3_run0 :=
  box17479_10_gram3_run0_eq

def box17479_10_gram3 : Tree 12 := .close 17 0xa690a65060a9a051a650a5b4a1b4ba51a051b541a041a1b551b4b154b581ba51b541
private theorem box17479_10_gram3_checked : box17479_10_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram3_run (by decide +kernel)

private def box17479_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram2_right.bind (run row17479Orientation.signs 3 0x213032102150))).map Grid.toRows)
private def box17479_10_gram4_run0 : Option (Grid 12) := box17479_10_gram4_run0Rows.map Grid.ofRows
private theorem box17479_10_gram4_run0_eq : (box17479_10_gram2_right.bind (run row17479Orientation.signs 3 0x213032102150)) = box17479_10_gram4_run0 := by decide +kernel

private theorem box17479_10_gram4_run : box17479_10_gram2_right.bind (run row17479Orientation.signs 3 0x213032102150) = box17479_10_gram4_run0 :=
  box17479_10_gram4_run0_eq

private def box17479_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram4_run0 0 0 0 5 (72108931745805) false).map Grid.toRows)
private def box17479_10_gram4_left : Option (Grid 12) := box17479_10_gram4_leftRows.map Grid.ofRows
private theorem box17479_10_gram4_left_eq : splitChild? row17479Orientation.signs box17479_10_gram4_run0 0 0 0 5 (72108931745805) false = box17479_10_gram4_left := by decide +kernel

private def box17479_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram4_run0 0 0 0 5 (72108931745805) true).map Grid.toRows)
private def box17479_10_gram4_right : Option (Grid 12) := box17479_10_gram4_rightRows.map Grid.ofRows
private theorem box17479_10_gram4_right_eq : splitChild? row17479Orientation.signs box17479_10_gram4_run0 0 0 0 5 (72108931745805) true = box17479_10_gram4_right := by decide +kernel

private def box17479_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram4_left.bind (run row17479Orientation.signs 18 0x906595626052953292315021215021305320512032105021915021303210926595602150))).map Grid.toRows)
private def box17479_10_gram5_run0 : Option (Grid 12) := box17479_10_gram5_run0Rows.map Grid.ofRows
private theorem box17479_10_gram5_run0_eq : (box17479_10_gram4_left.bind (run row17479Orientation.signs 18 0x906595626052953292315021215021305320512032105021915021303210926595602150)) = box17479_10_gram5_run0 := by decide +kernel

private theorem box17479_10_gram5_run : box17479_10_gram4_left.bind (run row17479Orientation.signs 18 0x906595626052953292315021215021305320512032105021915021303210926595602150) = box17479_10_gram5_run0 :=
  box17479_10_gram5_run0_eq

def box17479_10_gram5 : Tree 12 := .close 18 0x906595626052953292315021215021305320512032105021915021303210926595602150
private theorem box17479_10_gram5_checked : box17479_10_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram5_run (by decide +kernel)

private def box17479_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram4_right.bind (run row17479Orientation.signs 4 0xa041946060524051))).map Grid.toRows)
private def box17479_10_gram6_run0 : Option (Grid 12) := box17479_10_gram6_run0Rows.map Grid.ofRows
private theorem box17479_10_gram6_run0_eq : (box17479_10_gram4_right.bind (run row17479Orientation.signs 4 0xa041946060524051)) = box17479_10_gram6_run0 := by decide +kernel

private theorem box17479_10_gram6_run : box17479_10_gram4_right.bind (run row17479Orientation.signs 4 0xa041946060524051) = box17479_10_gram6_run0 :=
  box17479_10_gram6_run0_eq

private def box17479_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram6_run0 0 0 1 5 (95818242043254) false).map Grid.toRows)
private def box17479_10_gram6_left : Option (Grid 12) := box17479_10_gram6_leftRows.map Grid.ofRows
private theorem box17479_10_gram6_left_eq : splitChild? row17479Orientation.signs box17479_10_gram6_run0 0 0 1 5 (95818242043254) false = box17479_10_gram6_left := by decide +kernel

private def box17479_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram6_run0 0 0 1 5 (95818242043254) true).map Grid.toRows)
private def box17479_10_gram6_right : Option (Grid 12) := box17479_10_gram6_rightRows.map Grid.ofRows
private theorem box17479_10_gram6_right_eq : splitChild? row17479Orientation.signs box17479_10_gram6_run0 0 0 1 5 (95818242043254) true = box17479_10_gram6_right := by decide +kernel

private def box17479_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram6_left.bind (run row17479Orientation.signs 6 0xba51956095b4b9a4b581ba51))).map Grid.toRows)
private def box17479_10_gram7_run0 : Option (Grid 12) := box17479_10_gram7_run0Rows.map Grid.ofRows
private theorem box17479_10_gram7_run0_eq : (box17479_10_gram6_left.bind (run row17479Orientation.signs 6 0xba51956095b4b9a4b581ba51)) = box17479_10_gram7_run0 := by decide +kernel

private theorem box17479_10_gram7_run : box17479_10_gram6_left.bind (run row17479Orientation.signs 6 0xba51956095b4b9a4b581ba51) = box17479_10_gram7_run0 :=
  box17479_10_gram7_run0_eq

private def box17479_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram7_run0 0 0 0 5 (93864307418536) false).map Grid.toRows)
private def box17479_10_gram7_left : Option (Grid 12) := box17479_10_gram7_leftRows.map Grid.ofRows
private theorem box17479_10_gram7_left_eq : splitChild? row17479Orientation.signs box17479_10_gram7_run0 0 0 0 5 (93864307418536) false = box17479_10_gram7_left := by decide +kernel

private def box17479_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram7_run0 0 0 0 5 (93864307418536) true).map Grid.toRows)
private def box17479_10_gram7_right : Option (Grid 12) := box17479_10_gram7_rightRows.map Grid.ofRows
private theorem box17479_10_gram7_right_eq : splitChild? row17479Orientation.signs box17479_10_gram7_run0 0 0 0 5 (93864307418536) true = box17479_10_gram7_right := by decide +kernel

private def box17479_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram7_left.bind (run row17479Orientation.signs 12 0xb95195609150b598b9a797a5b98598536052956097505310))).map Grid.toRows)
private def box17479_10_gram8_run0 : Option (Grid 12) := box17479_10_gram8_run0Rows.map Grid.ofRows
private theorem box17479_10_gram8_run0_eq : (box17479_10_gram7_left.bind (run row17479Orientation.signs 12 0xb95195609150b598b9a797a5b98598536052956097505310)) = box17479_10_gram8_run0 := by decide +kernel

private theorem box17479_10_gram8_run : box17479_10_gram7_left.bind (run row17479Orientation.signs 12 0xb95195609150b598b9a797a5b98598536052956097505310) = box17479_10_gram8_run0 :=
  box17479_10_gram8_run0_eq

def box17479_10_gram8 : Tree 12 := .close 12 0xb95195609150b598b9a797a5b98598536052956097505310
private theorem box17479_10_gram8_checked : box17479_10_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram8_run (by decide +kernel)

private def box17479_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram7_right.bind (run row17479Orientation.signs 11 0x10939153905195315390956091509053605295605310))).map Grid.toRows)
private def box17479_10_gram9_run0 : Option (Grid 12) := box17479_10_gram9_run0Rows.map Grid.ofRows
private theorem box17479_10_gram9_run0_eq : (box17479_10_gram7_right.bind (run row17479Orientation.signs 11 0x10939153905195315390956091509053605295605310)) = box17479_10_gram9_run0 := by decide +kernel

private theorem box17479_10_gram9_run : box17479_10_gram7_right.bind (run row17479Orientation.signs 11 0x10939153905195315390956091509053605295605310) = box17479_10_gram9_run0 :=
  box17479_10_gram9_run0_eq

def box17479_10_gram9 : Tree 12 := .close 11 0x10939153905195315390956091509053605295605310
private theorem box17479_10_gram9_checked : box17479_10_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box17479_10_gram9_run (by decide +kernel)

def box17479_10_gram7 : Tree 12 := .split 6 0xba51956095b4b9a4b581ba51 0 5 (93864307418536) box17479_10_gram8 box17479_10_gram9
private theorem box17479_10_gram7_checked : box17479_10_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box17479_10_gram7_run box17479_10_gram7_left_eq box17479_10_gram7_right_eq box17479_10_gram8_checked box17479_10_gram9_checked

private def box17479_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram6_right.bind (run row17479Orientation.signs 14 0x7095a3502130321097a5a0959560954021303210ba51425140512150))).map Grid.toRows)
private def box17479_10_gram10_run0 : Option (Grid 12) := box17479_10_gram10_run0Rows.map Grid.ofRows
private theorem box17479_10_gram10_run0_eq : (box17479_10_gram6_right.bind (run row17479Orientation.signs 14 0x7095a3502130321097a5a0959560954021303210ba51425140512150)) = box17479_10_gram10_run0 := by decide +kernel

private theorem box17479_10_gram10_run : box17479_10_gram6_right.bind (run row17479Orientation.signs 14 0x7095a3502130321097a5a0959560954021303210ba51425140512150) = box17479_10_gram10_run0 :=
  box17479_10_gram10_run0_eq

private def box17479_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram10_run0 0 0 0 5 (93864307418536) false).map Grid.toRows)
private def box17479_10_gram10_left : Option (Grid 12) := box17479_10_gram10_leftRows.map Grid.ofRows
private theorem box17479_10_gram10_left_eq : splitChild? row17479Orientation.signs box17479_10_gram10_run0 0 0 0 5 (93864307418536) false = box17479_10_gram10_left := by decide +kernel

private def box17479_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram10_run0 0 0 0 5 (93864307418536) true).map Grid.toRows)
private def box17479_10_gram10_right : Option (Grid 12) := box17479_10_gram10_rightRows.map Grid.ofRows
private theorem box17479_10_gram10_right_eq : splitChild? row17479Orientation.signs box17479_10_gram10_run0 0 0 0 5 (93864307418536) true = box17479_10_gram10_right := by decide +kernel

private def box17479_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram10_left.bind (run row17479Orientation.signs 32 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231b3219560946097506450a250213071203210b9a7a297b28797a5a3957195a095a0759265985342539053a0436052405192314321956097509150715021505310))).map Grid.toRows)
private def box17479_10_gram11_run0 : Option (Grid 12) := box17479_10_gram11_run0Rows.map Grid.ofRows
private theorem box17479_10_gram11_run0_eq : (box17479_10_gram10_left.bind (run row17479Orientation.signs 32 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231b3219560946097506450a250213071203210b9a7a297b28797a5a3957195a095a0759265985342539053a0436052405192314321956097509150715021505310)) = box17479_10_gram11_run0 := by decide +kernel

private def box17479_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram11_run0.bind (run row17479Orientation.signs 16 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231))).map Grid.toRows)
private def box17479_10_gram11_run32 : Option (Grid 12) := box17479_10_gram11_run32Rows.map Grid.ofRows
private theorem box17479_10_gram11_run32_eq : (box17479_10_gram11_run0.bind (run row17479Orientation.signs 16 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231)) = box17479_10_gram11_run32 := by decide +kernel

private theorem box17479_10_gram11_run : box17479_10_gram10_left.bind (run row17479Orientation.signs 48 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231b3219560946097506450a250213071203210b9a7a297b28797a5a3957195a095a0759265985342539053a0436052405192314321956097509150715021505310) = box17479_10_gram11_run32 :=
  run_from_eq row17479Orientation.signs 32 16 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231b3219560946097506450a250213071203210b9a7a297b28797a5a3957195a095a0759265985342539053a0436052405192314321956097509150715021505310 box17479_10_gram11_run0_eq (box17479_10_gram11_run32_eq)

def box17479_10_gram11 : Tree 12 := .close 48 0x92b8b298b9a7b29797a58295926598537592b982b942ba329832b27142519231b3219560946097506450a250213071203210b9a7a297b28797a5a3957195a095a0759265985342539053a0436052405192314321956097509150715021505310
private theorem box17479_10_gram11_checked : box17479_10_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram11_run (by decide +kernel)

private def box17479_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram10_right.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5a3957195a09570959265619390536352b942865143219560946097506450925042509150715061506340321097a5425390536152605240514321956021505310))).map Grid.toRows)
private def box17479_10_gram12_run0 : Option (Grid 12) := box17479_10_gram12_run0Rows.map Grid.ofRows
private theorem box17479_10_gram12_run0_eq : (box17479_10_gram10_right.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5a3957195a09570959265619390536352b942865143219560946097506450925042509150715061506340321097a5425390536152605240514321956021505310)) = box17479_10_gram12_run0 := by decide +kernel

private def box17479_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram12_run0.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5))).map Grid.toRows)
private def box17479_10_gram12_run32 : Option (Grid 12) := box17479_10_gram12_run32Rows.map Grid.ofRows
private theorem box17479_10_gram12_run32_eq : (box17479_10_gram12_run0.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5)) = box17479_10_gram12_run32 := by decide +kernel

private def box17479_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram12_run32.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a690))).map Grid.toRows)
private def box17479_10_gram12_run64 : Option (Grid 12) := box17479_10_gram12_run64Rows.map Grid.ofRows
private theorem box17479_10_gram12_run64_eq : (box17479_10_gram12_run32.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a690)) = box17479_10_gram12_run64 := by decide +kernel

private def box17479_10_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram12_run64.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681))).map Grid.toRows)
private def box17479_10_gram12_run96 : Option (Grid 12) := box17479_10_gram12_run96Rows.map Grid.ofRows
private theorem box17479_10_gram12_run96_eq : (box17479_10_gram12_run64.bind (run row17479Orientation.signs 32 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681)) = box17479_10_gram12_run96 := by decide +kernel

private def box17479_10_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram12_run96.bind (run row17479Orientation.signs 1 0x1083))).map Grid.toRows)
private def box17479_10_gram12_run128 : Option (Grid 12) := box17479_10_gram12_run128Rows.map Grid.ofRows
private theorem box17479_10_gram12_run128_eq : (box17479_10_gram12_run96.bind (run row17479Orientation.signs 1 0x1083)) = box17479_10_gram12_run128 := by decide +kernel

private theorem box17479_10_gram12_run : box17479_10_gram10_right.bind (run row17479Orientation.signs 129 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5a3957195a09570959265619390536352b942865143219560946097506450925042509150715061506340321097a5425390536152605240514321956021505310) = box17479_10_gram12_run128 :=
  run_from_eq row17479Orientation.signs 32 97 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5a3957195a09570959265619390536352b942865143219560946097506450925042509150715061506340321097a5425390536152605240514321956021505310 box17479_10_gram12_run0_eq (run_from_eq row17479Orientation.signs 32 65 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5 box17479_10_gram12_run32_eq (run_from_eq row17479Orientation.signs 32 33 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a690 box17479_10_gram12_run64_eq (run_from_eq row17479Orientation.signs 32 1 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681 box17479_10_gram12_run96_eq (box17479_10_gram12_run128_eq))))

def box17479_10_gram12 : Tree 12 := .close 129 0x1083817373b281b2b38273828072803287b182b1b2818721b32121307320321021b8b29797a57095a5b4b1a4ba648193b983b583985398b27592b982b382ba32b681b571b271b6909560975092507150b9a7b6a7a29797a5a19571957095b685a17591759265b3a4b1a4a164b0646193985390537592b072ba329832b571b271a69095609750925071506310a29797a5a3957195a0957095a175a0759265b3a461939053a243a14376927592b382b271b641956097507650925071506310b28797a5a3957195a09570959265619390536352b942865143219560946097506450925042509150715061506340321097a5425390536152605240514321956021505310
private theorem box17479_10_gram12_checked : box17479_10_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box17479_10_gram12_run (by decide +kernel)

def box17479_10_gram10 : Tree 12 := .split 14 0x7095a3502130321097a5a0959560954021303210ba51425140512150 0 5 (93864307418536) box17479_10_gram11 box17479_10_gram12
private theorem box17479_10_gram10_checked : box17479_10_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_10_gram10_run box17479_10_gram10_left_eq box17479_10_gram10_right_eq box17479_10_gram11_checked box17479_10_gram12_checked

def box17479_10_gram6 : Tree 12 := .split 4 0xa041946060524051 1 5 (95818242043254) box17479_10_gram7 box17479_10_gram10
private theorem box17479_10_gram6_checked : box17479_10_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box17479_10_gram6_run box17479_10_gram6_left_eq box17479_10_gram6_right_eq box17479_10_gram7_checked box17479_10_gram10_checked

def box17479_10_gram4 : Tree 12 := .split 3 0x213032102150 0 5 (72108931745805) box17479_10_gram5 box17479_10_gram6
private theorem box17479_10_gram4_checked : box17479_10_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_10_gram4_run box17479_10_gram4_left_eq box17479_10_gram4_right_eq box17479_10_gram5_checked box17479_10_gram6_checked

def box17479_10_gram2 : Tree 12 := .split 0 0x0 1 5 (73411554828950) box17479_10_gram3 box17479_10_gram4
private theorem box17479_10_gram2_checked : box17479_10_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_10_gram2_run box17479_10_gram2_left_eq box17479_10_gram2_right_eq box17479_10_gram3_checked box17479_10_gram4_checked

private def box17479_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram1_right.bind (run row17479Orientation.signs 7 0x4031431040314310403143104051))).map Grid.toRows)
private def box17479_10_gram13_run0 : Option (Grid 12) := box17479_10_gram13_run0Rows.map Grid.ofRows
private theorem box17479_10_gram13_run0_eq : (box17479_10_gram1_right.bind (run row17479Orientation.signs 7 0x4031431040314310403143104051)) = box17479_10_gram13_run0 := by decide +kernel

private theorem box17479_10_gram13_run : box17479_10_gram1_right.bind (run row17479Orientation.signs 7 0x4031431040314310403143104051) = box17479_10_gram13_run0 :=
  box17479_10_gram13_run0_eq

private def box17479_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram13_run0 0 0 1 5 (73411554828950) false).map Grid.toRows)
private def box17479_10_gram13_left : Option (Grid 12) := box17479_10_gram13_leftRows.map Grid.ofRows
private theorem box17479_10_gram13_left_eq : splitChild? row17479Orientation.signs box17479_10_gram13_run0 0 0 1 5 (73411554828950) false = box17479_10_gram13_left := by decide +kernel

private def box17479_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram13_run0 0 0 1 5 (73411554828950) true).map Grid.toRows)
private def box17479_10_gram13_right : Option (Grid 12) := box17479_10_gram13_rightRows.map Grid.ofRows
private theorem box17479_10_gram13_right_eq : splitChild? row17479Orientation.signs box17479_10_gram13_run0 0 0 1 5 (73411554828950) true = box17479_10_gram13_right := by decide +kernel

private def box17479_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram13_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17479_10_gram14_run0 : Option (Grid 12) := box17479_10_gram14_run0Rows.map Grid.ofRows
private theorem box17479_10_gram14_run0_eq : (box17479_10_gram13_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310)) = box17479_10_gram14_run0 := by decide +kernel

private theorem box17479_10_gram14_run : box17479_10_gram13_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310) = box17479_10_gram14_run0 :=
  box17479_10_gram14_run0_eq

def box17479_10_gram14 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17479_10_gram14_checked : box17479_10_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram14_run (by decide +kernel)

private def box17479_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram13_right.bind (run row17479Orientation.signs 11 0x60525041403143104031431040314310405140314310))).map Grid.toRows)
private def box17479_10_gram15_run0 : Option (Grid 12) := box17479_10_gram15_run0Rows.map Grid.ofRows
private theorem box17479_10_gram15_run0_eq : (box17479_10_gram13_right.bind (run row17479Orientation.signs 11 0x60525041403143104031431040314310405140314310)) = box17479_10_gram15_run0 := by decide +kernel

private theorem box17479_10_gram15_run : box17479_10_gram13_right.bind (run row17479Orientation.signs 11 0x60525041403143104031431040314310405140314310) = box17479_10_gram15_run0 :=
  box17479_10_gram15_run0_eq

private def box17479_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram15_run0 0 0 0 5 (148921654344057) false).map Grid.toRows)
private def box17479_10_gram15_left : Option (Grid 12) := box17479_10_gram15_leftRows.map Grid.ofRows
private theorem box17479_10_gram15_left_eq : splitChild? row17479Orientation.signs box17479_10_gram15_run0 0 0 0 5 (148921654344057) false = box17479_10_gram15_left := by decide +kernel

private def box17479_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram15_run0 0 0 0 5 (148921654344057) true).map Grid.toRows)
private def box17479_10_gram15_right : Option (Grid 12) := box17479_10_gram15_rightRows.map Grid.ofRows
private theorem box17479_10_gram15_right_eq : splitChild? row17479Orientation.signs box17479_10_gram15_run0 0 0 0 5 (148921654344057) true = box17479_10_gram15_right := by decide +kernel

private def box17479_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram15_left.bind (run row17479Orientation.signs 9 0x6193915097a5956095406340946092606052))).map Grid.toRows)
private def box17479_10_gram16_run0 : Option (Grid 12) := box17479_10_gram16_run0Rows.map Grid.ofRows
private theorem box17479_10_gram16_run0_eq : (box17479_10_gram15_left.bind (run row17479Orientation.signs 9 0x6193915097a5956095406340946092606052)) = box17479_10_gram16_run0 := by decide +kernel

private theorem box17479_10_gram16_run : box17479_10_gram15_left.bind (run row17479Orientation.signs 9 0x6193915097a5956095406340946092606052) = box17479_10_gram16_run0 :=
  box17479_10_gram16_run0_eq

private def box17479_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram16_run0 0 0 1 5 (95818242043254) false).map Grid.toRows)
private def box17479_10_gram16_left : Option (Grid 12) := box17479_10_gram16_leftRows.map Grid.ofRows
private theorem box17479_10_gram16_left_eq : splitChild? row17479Orientation.signs box17479_10_gram16_run0 0 0 1 5 (95818242043254) false = box17479_10_gram16_left := by decide +kernel

private def box17479_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram16_run0 0 0 1 5 (95818242043254) true).map Grid.toRows)
private def box17479_10_gram16_right : Option (Grid 12) := box17479_10_gram16_rightRows.map Grid.ofRows
private theorem box17479_10_gram16_right_eq : splitChild? row17479Orientation.signs box17479_10_gram16_run0 0 0 1 5 (95818242043254) true = box17479_10_gram16_right := by decide +kernel

private def box17479_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram16_left.bind (run row17479Orientation.signs 5 0x51202195926595315310))).map Grid.toRows)
private def box17479_10_gram17_run0 : Option (Grid 12) := box17479_10_gram17_run0Rows.map Grid.ofRows
private theorem box17479_10_gram17_run0_eq : (box17479_10_gram16_left.bind (run row17479Orientation.signs 5 0x51202195926595315310)) = box17479_10_gram17_run0 := by decide +kernel

private theorem box17479_10_gram17_run : box17479_10_gram16_left.bind (run row17479Orientation.signs 5 0x51202195926595315310) = box17479_10_gram17_run0 :=
  box17479_10_gram17_run0_eq

def box17479_10_gram17 : Tree 12 := .close 5 0x51202195926595315310
private theorem box17479_10_gram17_checked : box17479_10_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram17_run (by decide +kernel)

private def box17479_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram16_right.bind (run row17479Orientation.signs 7 0xb685b58186514251405161502150))).map Grid.toRows)
private def box17479_10_gram18_run0 : Option (Grid 12) := box17479_10_gram18_run0Rows.map Grid.ofRows
private theorem box17479_10_gram18_run0_eq : (box17479_10_gram16_right.bind (run row17479Orientation.signs 7 0xb685b58186514251405161502150)) = box17479_10_gram18_run0 := by decide +kernel

private theorem box17479_10_gram18_run : box17479_10_gram16_right.bind (run row17479Orientation.signs 7 0xb685b58186514251405161502150) = box17479_10_gram18_run0 :=
  box17479_10_gram18_run0_eq

private def box17479_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram18_run0 0 0 0 5 (132270668717662) false).map Grid.toRows)
private def box17479_10_gram18_left : Option (Grid 12) := box17479_10_gram18_leftRows.map Grid.ofRows
private theorem box17479_10_gram18_left_eq : splitChild? row17479Orientation.signs box17479_10_gram18_run0 0 0 0 5 (132270668717662) false = box17479_10_gram18_left := by decide +kernel

private def box17479_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_10_gram18_run0 0 0 0 5 (132270668717662) true).map Grid.toRows)
private def box17479_10_gram18_right : Option (Grid 12) := box17479_10_gram18_rightRows.map Grid.ofRows
private theorem box17479_10_gram18_right_eq : splitChild? row17479Orientation.signs box17479_10_gram18_run0 0 0 0 5 (132270668717662) true = box17479_10_gram18_right := by decide +kernel

private def box17479_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram18_left.bind (run row17479Orientation.signs 32 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b98098609560425071506150324098306310b28797a5a39570958065b064b05461938093985342539053a0436052b9424031432195609250425061502150324063105310))).map Grid.toRows)
private def box17479_10_gram19_run0 : Option (Grid 12) := box17479_10_gram19_run0Rows.map Grid.ofRows
private theorem box17479_10_gram19_run0_eq : (box17479_10_gram18_left.bind (run row17479Orientation.signs 32 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b98098609560425071506150324098306310b28797a5a39570958065b064b05461938093985342539053a0436052b9424031432195609250425061502150324063105310)) = box17479_10_gram19_run0 := by decide +kernel

private def box17479_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram19_run0.bind (run row17479Orientation.signs 32 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b9809860))).map Grid.toRows)
private def box17479_10_gram19_run32 : Option (Grid 12) := box17479_10_gram19_run32Rows.map Grid.ofRows
private theorem box17479_10_gram19_run32_eq : (box17479_10_gram19_run0.bind (run row17479Orientation.signs 32 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b9809860)) = box17479_10_gram19_run32 := by decide +kernel

private def box17479_10_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram19_run32.bind (run row17479Orientation.signs 26 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a6908690539095609460))).map Grid.toRows)
private def box17479_10_gram19_run64 : Option (Grid 12) := box17479_10_gram19_run64Rows.map Grid.ofRows
private theorem box17479_10_gram19_run64_eq : (box17479_10_gram19_run32.bind (run row17479Orientation.signs 26 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a6908690539095609460)) = box17479_10_gram19_run64 := by decide +kernel

private theorem box17479_10_gram19_run : box17479_10_gram18_left.bind (run row17479Orientation.signs 90 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b98098609560425071506150324098306310b28797a5a39570958065b064b05461938093985342539053a0436052b9424031432195609250425061502150324063105310) = box17479_10_gram19_run64 :=
  run_from_eq row17479Orientation.signs 32 58 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b98098609560425071506150324098306310b28797a5a39570958065b064b05461938093985342539053a0436052b9424031432195609250425061502150324063105310 box17479_10_gram19_run0_eq (run_from_eq row17479Orientation.signs 32 26 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b9809860 box17479_10_gram19_run32_eq (box17479_10_gram19_run64_eq))

def box17479_10_gram19 : Tree 12 := .close 90 0x92b898b7b9a7b2a7ba97a29797a592658265b9a4a5437592b98287b1b281b271ba619751a23187214321a690869053909560946064509250425071502150324098309430813097a571a5a395a195a0957095a07592658265619351938093a15391539053a543a143b681403143218690b98098609560425071506150324098306310b28797a5a39570958065b064b05461938093985342539053a0436052b9424031432195609250425061502150324063105310
private theorem box17479_10_gram19_checked : box17479_10_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box17479_10_gram19_run (by decide +kernel)

private def box17479_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram18_right.bind (run row17479Orientation.signs 4 0x5296953192505310))).map Grid.toRows)
private def box17479_10_gram20_run0 : Option (Grid 12) := box17479_10_gram20_run0Rows.map Grid.ofRows
private theorem box17479_10_gram20_run0_eq : (box17479_10_gram18_right.bind (run row17479Orientation.signs 4 0x5296953192505310)) = box17479_10_gram20_run0 := by decide +kernel

private theorem box17479_10_gram20_run : box17479_10_gram18_right.bind (run row17479Orientation.signs 4 0x5296953192505310) = box17479_10_gram20_run0 :=
  box17479_10_gram20_run0_eq

def box17479_10_gram20 : Tree 12 := .close 4 0x5296953192505310
private theorem box17479_10_gram20_checked : box17479_10_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box17479_10_gram20_run (by decide +kernel)

def box17479_10_gram18 : Tree 12 := .split 7 0xb685b58186514251405161502150 0 5 (132270668717662) box17479_10_gram19 box17479_10_gram20
private theorem box17479_10_gram18_checked : box17479_10_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box17479_10_gram18_run box17479_10_gram18_left_eq box17479_10_gram18_right_eq box17479_10_gram19_checked box17479_10_gram20_checked

def box17479_10_gram16 : Tree 12 := .split 9 0x6193915097a5956095406340946092606052 1 5 (95818242043254) box17479_10_gram17 box17479_10_gram18
private theorem box17479_10_gram16_checked : box17479_10_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box17479_10_gram16_run box17479_10_gram16_left_eq box17479_10_gram16_right_eq box17479_10_gram17_checked box17479_10_gram18_checked

private def box17479_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_10_gram15_right.bind (run row17479Orientation.signs 30 0x954095209420926590659043956260525041923140319460425021503240914095309430431092654053954391435041403194604350425095305310))).map Grid.toRows)
private def box17479_10_gram21_run0 : Option (Grid 12) := box17479_10_gram21_run0Rows.map Grid.ofRows
private theorem box17479_10_gram21_run0_eq : (box17479_10_gram15_right.bind (run row17479Orientation.signs 30 0x954095209420926590659043956260525041923140319460425021503240914095309430431092654053954391435041403194604350425095305310)) = box17479_10_gram21_run0 := by decide +kernel

private theorem box17479_10_gram21_run : box17479_10_gram15_right.bind (run row17479Orientation.signs 30 0x954095209420926590659043956260525041923140319460425021503240914095309430431092654053954391435041403194604350425095305310) = box17479_10_gram21_run0 :=
  box17479_10_gram21_run0_eq

def box17479_10_gram21 : Tree 12 := .close 30 0x954095209420926590659043956260525041923140319460425021503240914095309430431092654053954391435041403194604350425095305310
private theorem box17479_10_gram21_checked : box17479_10_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box17479_10_gram21_run (by decide +kernel)

def box17479_10_gram15 : Tree 12 := .split 11 0x60525041403143104031431040314310405140314310 0 5 (148921654344057) box17479_10_gram16 box17479_10_gram21
private theorem box17479_10_gram15_checked : box17479_10_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box17479_10_gram15_run box17479_10_gram15_left_eq box17479_10_gram15_right_eq box17479_10_gram16_checked box17479_10_gram21_checked

def box17479_10_gram13 : Tree 12 := .split 7 0x4031431040314310403143104051 1 5 (73411554828950) box17479_10_gram14 box17479_10_gram15
private theorem box17479_10_gram13_checked : box17479_10_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_10_gram13_run box17479_10_gram13_left_eq box17479_10_gram13_right_eq box17479_10_gram14_checked box17479_10_gram15_checked

def box17479_10_gram1 : Tree 12 := .split 0 0x0 0 5 (115619683091268) box17479_10_gram2 box17479_10_gram13
theorem box17479_10_gram1_checked : box17479_10_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_10_gram1_run box17479_10_gram1_left_eq box17479_10_gram1_right_eq box17479_10_gram2_checked box17479_10_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
