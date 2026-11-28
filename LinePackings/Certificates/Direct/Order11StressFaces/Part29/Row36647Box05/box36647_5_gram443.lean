module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram421_right.bind (run row36647Orientation.signs 8 0x2150506260525062605250626052a26598648654506276526052))).map Grid.toRows)
private def box36647_5_gram443_run0 : Option (Grid 11) := box36647_5_gram443_run0Rows.map Grid.ofRows
private theorem box36647_5_gram443_run0_eq : (box36647_5_gram421_right.bind (run row36647Orientation.signs 8 0x2150506260525062605250626052a26598648654506276526052)) = box36647_5_gram443_run0 := by decide +kernel

private def box36647_5_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram443_run0.bind (run row36647Orientation.signs 5 0x21505062605250626052))).map Grid.toRows)
private def box36647_5_gram443_run8 : Option (Grid 11) := box36647_5_gram443_run8Rows.map Grid.ofRows
private theorem box36647_5_gram443_run8_eq : (box36647_5_gram443_run0.bind (run row36647Orientation.signs 5 0x21505062605250626052)) = box36647_5_gram443_run8 := by decide +kernel

private theorem box36647_5_gram443_run : box36647_5_gram421_right.bind (run row36647Orientation.signs 13 0x2150506260525062605250626052a26598648654506276526052) = box36647_5_gram443_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x2150506260525062605250626052a26598648654506276526052 box36647_5_gram443_run0_eq (box36647_5_gram443_run8_eq)

private def box36647_5_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram443_run8 0 0 4 5 (120189499548353) false).map Grid.toRows)
private def box36647_5_gram443_left : Option (Grid 11) := box36647_5_gram443_leftRows.map Grid.ofRows
private theorem box36647_5_gram443_left_eq : splitChild? row36647Orientation.signs box36647_5_gram443_run8 0 0 4 5 (120189499548353) false = box36647_5_gram443_left := by decide +kernel

private def box36647_5_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram443_run8 0 0 4 5 (120189499548353) true).map Grid.toRows)
private def box36647_5_gram443_right : Option (Grid 11) := box36647_5_gram443_rightRows.map Grid.ofRows
private theorem box36647_5_gram443_right_eq : splitChild? row36647Orientation.signs box36647_5_gram443_run8 0 0 4 5 (120189499548353) true = box36647_5_gram443_right := by decide +kernel

private def box36647_5_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram443_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_5_gram444_run0 : Option (Grid 11) := box36647_5_gram444_run0Rows.map Grid.ofRows
private theorem box36647_5_gram444_run0_eq : (box36647_5_gram443_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_5_gram444_run0 := by decide +kernel

private theorem box36647_5_gram444_run : box36647_5_gram443_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_5_gram444_run0 :=
  box36647_5_gram444_run0_eq

private def box36647_5_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram444_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram444_left : Option (Grid 11) := box36647_5_gram444_leftRows.map Grid.ofRows
private theorem box36647_5_gram444_left_eq : splitChild? row36647Orientation.signs box36647_5_gram444_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram444_left := by decide +kernel

private def box36647_5_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram444_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram444_right : Option (Grid 11) := box36647_5_gram444_rightRows.map Grid.ofRows
private theorem box36647_5_gram444_right_eq : splitChild? row36647Orientation.signs box36647_5_gram444_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram444_right := by decide +kernel

private def box36647_5_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram444_left.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9649774967694915442977496a98692767465a265659498649564865476546154))).map Grid.toRows)
private def box36647_5_gram445_run0 : Option (Grid 11) := box36647_5_gram445_run0Rows.map Grid.ofRows
private theorem box36647_5_gram445_run0_eq : (box36647_5_gram444_left.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9649774967694915442977496a98692767465a265659498649564865476546154)) = box36647_5_gram445_run0 := by decide +kernel

private def box36647_5_gram445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram445_run0.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9649774967694915442977496a9869276))).map Grid.toRows)
private def box36647_5_gram445_run8 : Option (Grid 11) := box36647_5_gram445_run8Rows.map Grid.ofRows
private theorem box36647_5_gram445_run8_eq : (box36647_5_gram445_run0.bind (run row36647Orientation.signs 8 0x964292a1a961425121a9649774967694915442977496a9869276)) = box36647_5_gram445_run8 := by decide +kernel

private def box36647_5_gram445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram445_run8.bind (run row36647Orientation.signs 5 0x964292a1a961425121a9))).map Grid.toRows)
private def box36647_5_gram445_run16 : Option (Grid 11) := box36647_5_gram445_run16Rows.map Grid.ofRows
private theorem box36647_5_gram445_run16_eq : (box36647_5_gram445_run8.bind (run row36647Orientation.signs 5 0x964292a1a961425121a9)) = box36647_5_gram445_run16 := by decide +kernel

private theorem box36647_5_gram445_run : box36647_5_gram444_left.bind (run row36647Orientation.signs 21 0x964292a1a961425121a9649774967694915442977496a98692767465a265659498649564865476546154) = box36647_5_gram445_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x964292a1a961425121a9649774967694915442977496a98692767465a265659498649564865476546154 box36647_5_gram445_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x964292a1a961425121a9649774967694915442977496a9869276 box36647_5_gram445_run8_eq (box36647_5_gram445_run16_eq))

def box36647_5_gram445 : Tree 11 := .close 21 0x964292a1a961425121a9649774967694915442977496a98692767465a265659498649564865476546154
private theorem box36647_5_gram445_checked : box36647_5_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram444_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram445_run (by decide +kernel)

private def box36647_5_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram444_right.bind (run row36647Orientation.signs 8 0x42969264925442514296215492a1425121a942969276915492a1a9649564))).map Grid.toRows)
private def box36647_5_gram446_run0 : Option (Grid 11) := box36647_5_gram446_run0Rows.map Grid.ofRows
private theorem box36647_5_gram446_run0_eq : (box36647_5_gram444_right.bind (run row36647Orientation.signs 8 0x42969264925442514296215492a1425121a942969276915492a1a9649564)) = box36647_5_gram446_run0 := by decide +kernel

private def box36647_5_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram446_run0.bind (run row36647Orientation.signs 7 0x42969264925442514296215492a1))).map Grid.toRows)
private def box36647_5_gram446_run8 : Option (Grid 11) := box36647_5_gram446_run8Rows.map Grid.ofRows
private theorem box36647_5_gram446_run8_eq : (box36647_5_gram446_run0.bind (run row36647Orientation.signs 7 0x42969264925442514296215492a1)) = box36647_5_gram446_run8 := by decide +kernel

private theorem box36647_5_gram446_run : box36647_5_gram444_right.bind (run row36647Orientation.signs 15 0x42969264925442514296215492a1425121a942969276915492a1a9649564) = box36647_5_gram446_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x42969264925442514296215492a1425121a942969276915492a1a9649564 box36647_5_gram446_run0_eq (box36647_5_gram446_run8_eq)

def box36647_5_gram446 : Tree 11 := .close 15 0x42969264925442514296215492a1425121a942969276915492a1a9649564
private theorem box36647_5_gram446_checked : box36647_5_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram444_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram446_run (by decide +kernel)

def box36647_5_gram444 : Tree 11 := .split 2 0x91549564 4 6 (-171261116067001) box36647_5_gram445 box36647_5_gram446
private theorem box36647_5_gram444_checked : box36647_5_gram444.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram443_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram444_run box36647_5_gram444_left_eq box36647_5_gram444_right_eq box36647_5_gram445_checked box36647_5_gram446_checked

private def box36647_5_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram443_right.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a4526152429785a692767465a2656594956486544251))).map Grid.toRows)
private def box36647_5_gram447_run0 : Option (Grid 11) := box36647_5_gram447_run0Rows.map Grid.ofRows
private theorem box36647_5_gram447_run0_eq : (box36647_5_gram443_right.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a4526152429785a692767465a2656594956486544251)) = box36647_5_gram447_run0 := by decide +kernel

private def box36647_5_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run0.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a45261524297))).map Grid.toRows)
private def box36647_5_gram447_run8 : Option (Grid 11) := box36647_5_gram447_run8Rows.map Grid.ofRows
private theorem box36647_5_gram447_run8_eq : (box36647_5_gram447_run0.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a45261524297)) = box36647_5_gram447_run8 := by decide +kernel

private def box36647_5_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run8.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a56175))).map Grid.toRows)
private def box36647_5_gram447_run16 : Option (Grid 11) := box36647_5_gram447_run16Rows.map Grid.ofRows
private theorem box36647_5_gram447_run16_eq : (box36647_5_gram447_run8.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a56175)) = box36647_5_gram447_run16 := by decide +kernel

private def box36647_5_gram447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run16.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961))).map Grid.toRows)
private def box36647_5_gram447_run24 : Option (Grid 11) := box36647_5_gram447_run24Rows.map Grid.ofRows
private theorem box36647_5_gram447_run24_eq : (box36647_5_gram447_run16.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961)) = box36647_5_gram447_run24 := by decide +kernel

private def box36647_5_gram447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run24.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154))).map Grid.toRows)
private def box36647_5_gram447_run32 : Option (Grid 11) := box36647_5_gram447_run32Rows.map Grid.ofRows
private theorem box36647_5_gram447_run32_eq : (box36647_5_gram447_run24.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154)) = box36647_5_gram447_run32 := by decide +kernel

private def box36647_5_gram447_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run32.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a9))).map Grid.toRows)
private def box36647_5_gram447_run40 : Option (Grid 11) := box36647_5_gram447_run40Rows.map Grid.ofRows
private theorem box36647_5_gram447_run40_eq : (box36647_5_gram447_run32.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a9)) = box36647_5_gram447_run40 := by decide +kernel

private def box36647_5_gram447_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run40.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a94265425342))).map Grid.toRows)
private def box36647_5_gram447_run48 : Option (Grid 11) := box36647_5_gram447_run48Rows.map Grid.ofRows
private theorem box36647_5_gram447_run48_eq : (box36647_5_gram447_run40.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a94265425342)) = box36647_5_gram447_run48 := by decide +kernel

private def box36647_5_gram447_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run48.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a2549154))).map Grid.toRows)
private def box36647_5_gram447_run56 : Option (Grid 11) := box36647_5_gram447_run56Rows.map Grid.ofRows
private theorem box36647_5_gram447_run56_eq : (box36647_5_gram447_run48.bind (run row36647Orientation.signs 8 0x3120321021a932a692763176a375a26576946354a2549154)) = box36647_5_gram447_run56 := by decide +kernel

private def box36647_5_gram447_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram447_run56.bind (run row36647Orientation.signs 4 0x3120321021a932a6))).map Grid.toRows)
private def box36647_5_gram447_run64 : Option (Grid 11) := box36647_5_gram447_run64Rows.map Grid.ofRows
private theorem box36647_5_gram447_run64_eq : (box36647_5_gram447_run56.bind (run row36647Orientation.signs 4 0x3120321021a932a6)) = box36647_5_gram447_run64 := by decide +kernel

private theorem box36647_5_gram447_run : box36647_5_gram443_right.bind (run row36647Orientation.signs 68 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a4526152429785a692767465a2656594956486544251) = box36647_5_gram447_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a4526152429785a692767465a2656594956486544251 box36647_5_gram447_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a45261524297 box36647_5_gram447_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a56175 box36647_5_gram447_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961 box36647_5_gram447_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154 box36647_5_gram447_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a9 box36647_5_gram447_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a94265425342 box36647_5_gram447_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x3120321021a932a692763176a375a26576946354a2549154 box36647_5_gram447_run56_eq (box36647_5_gram447_run64_eq))))))))

def box36647_5_gram447 : Tree 11 := .close 68 0x3120321021a932a692763176a375a26576946354a25491547154a492956264526152a9426542534263a192a1a791a96142515341312021a963a874964296617532a47694a2549154715443729562a4526152a34292a1a961425121a942977496a986927686a561757694a254915471544372a4526152429785a692767465a2656594956486544251
private theorem box36647_5_gram447_checked : box36647_5_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram443_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram447_run (by decide +kernel)

def box36647_5_gram443 : Tree 11 := .split 13 0x2150506260525062605250626052a26598648654506276526052 4 5 (120189499548353) box36647_5_gram444 box36647_5_gram447
theorem box36647_5_gram443_checked : box36647_5_gram443.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram421_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram443_run box36647_5_gram443_left_eq box36647_5_gram443_right_eq box36647_5_gram444_checked box36647_5_gram447_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
