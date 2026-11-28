module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

/-! # Gram checks for row 11663 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram53_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_2_gram81_run0 : Option (Grid 12) := box11663_2_gram81_run0Rows.map Grid.ofRows
private theorem box11663_2_gram81_run0_eq : (box11663_2_gram53_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_2_gram81_run0 := by decide +kernel

private theorem box11663_2_gram81_run : box11663_2_gram53_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_2_gram81_run0 :=
  box11663_2_gram81_run0_eq

private def box11663_2_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram81_run0 0 0 3 11 (63039195157742) false).map Grid.toRows)
private def box11663_2_gram81_left : Option (Grid 12) := box11663_2_gram81_leftRows.map Grid.ofRows
private theorem box11663_2_gram81_left_eq : splitChild? row11663Orientation.signs box11663_2_gram81_run0 0 0 3 11 (63039195157742) false = box11663_2_gram81_left := by decide +kernel

private def box11663_2_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram81_run0 0 0 3 11 (63039195157742) true).map Grid.toRows)
private def box11663_2_gram81_right : Option (Grid 12) := box11663_2_gram81_rightRows.map Grid.ofRows
private theorem box11663_2_gram81_right_eq : splitChild? row11663Orientation.signs box11663_2_gram81_run0 0 0 3 11 (63039195157742) true = box11663_2_gram81_right := by decide +kernel

private def box11663_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram81_left.bind (run row11663Orientation.signs 4 0xb32032b6b063b230))).map Grid.toRows)
private def box11663_2_gram82_run0 : Option (Grid 12) := box11663_2_gram82_run0Rows.map Grid.ofRows
private theorem box11663_2_gram82_run0_eq : (box11663_2_gram81_left.bind (run row11663Orientation.signs 4 0xb32032b6b063b230)) = box11663_2_gram82_run0 := by decide +kernel

private theorem box11663_2_gram82_run : box11663_2_gram81_left.bind (run row11663Orientation.signs 4 0xb32032b6b063b230) = box11663_2_gram82_run0 :=
  box11663_2_gram82_run0_eq

def box11663_2_gram82 : Tree 12 := .close 4 0xb32032b6b063b230
private theorem box11663_2_gram82_checked : box11663_2_gram82.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram81_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram82_run (by decide +kernel)

private def box11663_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram81_right.bind (run row11663Orientation.signs 1 0x3260))).map Grid.toRows)
private def box11663_2_gram83_run0 : Option (Grid 12) := box11663_2_gram83_run0Rows.map Grid.ofRows
private theorem box11663_2_gram83_run0_eq : (box11663_2_gram81_right.bind (run row11663Orientation.signs 1 0x3260)) = box11663_2_gram83_run0 := by decide +kernel

private theorem box11663_2_gram83_run : box11663_2_gram81_right.bind (run row11663Orientation.signs 1 0x3260) = box11663_2_gram83_run0 :=
  box11663_2_gram83_run0_eq

private def box11663_2_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram83_run0 0 0 8 11 (-63039195157743) false).map Grid.toRows)
private def box11663_2_gram83_left : Option (Grid 12) := box11663_2_gram83_leftRows.map Grid.ofRows
private theorem box11663_2_gram83_left_eq : splitChild? row11663Orientation.signs box11663_2_gram83_run0 0 0 8 11 (-63039195157743) false = box11663_2_gram83_left := by decide +kernel

private def box11663_2_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram83_run0 0 0 8 11 (-63039195157743) true).map Grid.toRows)
private def box11663_2_gram83_right : Option (Grid 12) := box11663_2_gram83_rightRows.map Grid.ofRows
private theorem box11663_2_gram83_right_eq : splitChild? row11663Orientation.signs box11663_2_gram83_run0 0 0 8 11 (-63039195157743) true = box11663_2_gram83_right := by decide +kernel

private def box11663_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram83_left.bind (run row11663Orientation.signs 2 0x96b882b6))).map Grid.toRows)
private def box11663_2_gram84_run0 : Option (Grid 12) := box11663_2_gram84_run0Rows.map Grid.ofRows
private theorem box11663_2_gram84_run0_eq : (box11663_2_gram83_left.bind (run row11663Orientation.signs 2 0x96b882b6)) = box11663_2_gram84_run0 := by decide +kernel

private theorem box11663_2_gram84_run : box11663_2_gram83_left.bind (run row11663Orientation.signs 2 0x96b882b6) = box11663_2_gram84_run0 :=
  box11663_2_gram84_run0_eq

private def box11663_2_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram84_run0 0 0 0 11 (166224890194741) false).map Grid.toRows)
private def box11663_2_gram84_left : Option (Grid 12) := box11663_2_gram84_leftRows.map Grid.ofRows
private theorem box11663_2_gram84_left_eq : splitChild? row11663Orientation.signs box11663_2_gram84_run0 0 0 0 11 (166224890194741) false = box11663_2_gram84_left := by decide +kernel

private def box11663_2_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram84_run0 0 0 0 11 (166224890194741) true).map Grid.toRows)
private def box11663_2_gram84_right : Option (Grid 12) := box11663_2_gram84_rightRows.map Grid.ofRows
private theorem box11663_2_gram84_right_eq : splitChild? row11663Orientation.signs box11663_2_gram84_run0 0 0 0 11 (166224890194741) true = box11663_2_gram84_right := by decide +kernel

private def box11663_2_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram84_left.bind (run row11663Orientation.signs 3 0x32b0b26332b0))).map Grid.toRows)
private def box11663_2_gram85_run0 : Option (Grid 12) := box11663_2_gram85_run0Rows.map Grid.ofRows
private theorem box11663_2_gram85_run0_eq : (box11663_2_gram84_left.bind (run row11663Orientation.signs 3 0x32b0b26332b0)) = box11663_2_gram85_run0 := by decide +kernel

private theorem box11663_2_gram85_run : box11663_2_gram84_left.bind (run row11663Orientation.signs 3 0x32b0b26332b0) = box11663_2_gram85_run0 :=
  box11663_2_gram85_run0_eq

private def box11663_2_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram85_run0 0 0 3 11 (86682027774670) false).map Grid.toRows)
private def box11663_2_gram85_left : Option (Grid 12) := box11663_2_gram85_leftRows.map Grid.ofRows
private theorem box11663_2_gram85_left_eq : splitChild? row11663Orientation.signs box11663_2_gram85_run0 0 0 3 11 (86682027774670) false = box11663_2_gram85_left := by decide +kernel

private def box11663_2_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram85_run0 0 0 3 11 (86682027774670) true).map Grid.toRows)
private def box11663_2_gram85_right : Option (Grid 12) := box11663_2_gram85_rightRows.map Grid.ofRows
private theorem box11663_2_gram85_right_eq : splitChild? row11663Orientation.signs box11663_2_gram85_run0 0 0 3 11 (86682027774670) true = box11663_2_gram85_right := by decide +kernel

private def box11663_2_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram85_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230))).map Grid.toRows)
private def box11663_2_gram86_run0 : Option (Grid 12) := box11663_2_gram86_run0Rows.map Grid.ofRows
private theorem box11663_2_gram86_run0_eq : (box11663_2_gram85_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230)) = box11663_2_gram86_run0 := by decide +kernel

private theorem box11663_2_gram86_run : box11663_2_gram85_left.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230) = box11663_2_gram86_run0 :=
  box11663_2_gram86_run0_eq

def box11663_2_gram86 : Tree 12 := .close 5 0xb32032b6b26332b0b230
private theorem box11663_2_gram86_checked : box11663_2_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram85_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram86_run (by decide +kernel)

private def box11663_2_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram85_right.bind (run row11663Orientation.signs 14 0xb26382b0213032b0b263603232b0b26332b070b360b3b26332b0b130))).map Grid.toRows)
private def box11663_2_gram87_run0 : Option (Grid 12) := box11663_2_gram87_run0Rows.map Grid.ofRows
private theorem box11663_2_gram87_run0_eq : (box11663_2_gram85_right.bind (run row11663Orientation.signs 14 0xb26382b0213032b0b263603232b0b26332b070b360b3b26332b0b130)) = box11663_2_gram87_run0 := by decide +kernel

private theorem box11663_2_gram87_run : box11663_2_gram85_right.bind (run row11663Orientation.signs 14 0xb26382b0213032b0b263603232b0b26332b070b360b3b26332b0b130) = box11663_2_gram87_run0 :=
  box11663_2_gram87_run0_eq

private def box11663_2_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram87_run0 0 0 8 11 (-86682027774671) false).map Grid.toRows)
private def box11663_2_gram87_left : Option (Grid 12) := box11663_2_gram87_leftRows.map Grid.ofRows
private theorem box11663_2_gram87_left_eq : splitChild? row11663Orientation.signs box11663_2_gram87_run0 0 0 8 11 (-86682027774671) false = box11663_2_gram87_left := by decide +kernel

private def box11663_2_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram87_run0 0 0 8 11 (-86682027774671) true).map Grid.toRows)
private def box11663_2_gram87_right : Option (Grid 12) := box11663_2_gram87_rightRows.map Grid.ofRows
private theorem box11663_2_gram87_right_eq : splitChild? row11663Orientation.signs box11663_2_gram87_run0 0 0 8 11 (-86682027774671) true = box11663_2_gram87_right := by decide +kernel

private def box11663_2_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram87_left.bind (run row11663Orientation.signs 17 0xb860609890b680b6b08660826032823132b0b280813096b821b860b882b680b681b3))).map Grid.toRows)
private def box11663_2_gram88_run0 : Option (Grid 12) := box11663_2_gram88_run0Rows.map Grid.ofRows
private theorem box11663_2_gram88_run0_eq : (box11663_2_gram87_left.bind (run row11663Orientation.signs 17 0xb860609890b680b6b08660826032823132b0b280813096b821b860b882b680b681b3)) = box11663_2_gram88_run0 := by decide +kernel

private theorem box11663_2_gram88_run : box11663_2_gram87_left.bind (run row11663Orientation.signs 17 0xb860609890b680b6b08660826032823132b0b280813096b821b860b882b680b681b3) = box11663_2_gram88_run0 :=
  box11663_2_gram88_run0_eq

def box11663_2_gram88 : Tree 12 := .close 17 0xb860609890b680b6b08660826032823132b0b280813096b821b860b882b680b681b3
private theorem box11663_2_gram88_checked : box11663_2_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram87_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram88_run (by decide +kernel)

private def box11663_2_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram87_right.bind (run row11663Orientation.signs 32 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b430432042934031432190b642a56493a2934293a3924391932191b8a0b860b892b680b69132813261326130213096b893b892b860b892b6218381b2603282b032b0b280))).map Grid.toRows)
private def box11663_2_gram89_run0 : Option (Grid 12) := box11663_2_gram89_run0Rows.map Grid.ofRows
private theorem box11663_2_gram89_run0_eq : (box11663_2_gram87_right.bind (run row11663Orientation.signs 32 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b430432042934031432190b642a56493a2934293a3924391932191b8a0b860b892b680b69132813261326130213096b893b892b860b892b6218381b2603282b032b0b280)) = box11663_2_gram89_run0 := by decide +kernel

private def box11663_2_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram89_run0.bind (run row11663Orientation.signs 32 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b4304320))).map Grid.toRows)
private def box11663_2_gram89_run32 : Option (Grid 12) := box11663_2_gram89_run32Rows.map Grid.ofRows
private theorem box11663_2_gram89_run32_eq : (box11663_2_gram89_run0.bind (run row11663Orientation.signs 32 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b4304320)) = box11663_2_gram89_run32 := by decide +kernel

private def box11663_2_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram89_run32.bind (run row11663Orientation.signs 25 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293))).map Grid.toRows)
private def box11663_2_gram89_run64 : Option (Grid 12) := box11663_2_gram89_run64Rows.map Grid.ofRows
private theorem box11663_2_gram89_run64_eq : (box11663_2_gram89_run32.bind (run row11663Orientation.signs 25 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293)) = box11663_2_gram89_run64 := by decide +kernel

private theorem box11663_2_gram89_run : box11663_2_gram87_right.bind (run row11663Orientation.signs 89 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b430432042934031432190b642a56493a2934293a3924391932191b8a0b860b892b680b69132813261326130213096b893b892b860b892b6218381b2603282b032b0b280) = box11663_2_gram89_run64 :=
  run_from_eq row11663Orientation.signs 32 57 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b430432042934031432190b642a56493a2934293a3924391932191b8a0b860b892b680b69132813261326130213096b893b892b860b892b6218381b2603282b032b0b280 box11663_2_gram89_run0_eq (run_from_eq row11663Orientation.signs 32 25 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b4304320 box11663_2_gram89_run32_eq (box11663_2_gram89_run64_eq))

private def box11663_2_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram89_run64 0 0 0 11 (146889239862455) false).map Grid.toRows)
private def box11663_2_gram89_left : Option (Grid 12) := box11663_2_gram89_leftRows.map Grid.ofRows
private theorem box11663_2_gram89_left_eq : splitChild? row11663Orientation.signs box11663_2_gram89_run64 0 0 0 11 (146889239862455) false = box11663_2_gram89_left := by decide +kernel

private def box11663_2_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram89_run64 0 0 0 11 (146889239862455) true).map Grid.toRows)
private def box11663_2_gram89_right : Option (Grid 12) := box11663_2_gram89_rightRows.map Grid.ofRows
private theorem box11663_2_gram89_right_eq : splitChild? row11663Orientation.signs box11663_2_gram89_run64 0 0 0 11 (146889239862455) true = box11663_2_gram89_right := by decide +kernel

private def box11663_2_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram89_left.bind (run row11663Orientation.signs 2 0x643232b0))).map Grid.toRows)
private def box11663_2_gram90_run0 : Option (Grid 12) := box11663_2_gram90_run0Rows.map Grid.ofRows
private theorem box11663_2_gram90_run0_eq : (box11663_2_gram89_left.bind (run row11663Orientation.signs 2 0x643232b0)) = box11663_2_gram90_run0 := by decide +kernel

private theorem box11663_2_gram90_run : box11663_2_gram89_left.bind (run row11663Orientation.signs 2 0x643232b0) = box11663_2_gram90_run0 :=
  box11663_2_gram90_run0_eq

def box11663_2_gram90 : Tree 12 := .close 2 0x643232b0
private theorem box11663_2_gram90_checked : box11663_2_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram89_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram90_run (by decide +kernel)

private def box11663_2_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram89_right.bind (run row11663Orientation.signs 3 0x643232b0b230))).map Grid.toRows)
private def box11663_2_gram91_run0 : Option (Grid 12) := box11663_2_gram91_run0Rows.map Grid.ofRows
private theorem box11663_2_gram91_run0_eq : (box11663_2_gram89_right.bind (run row11663Orientation.signs 3 0x643232b0b230)) = box11663_2_gram91_run0 := by decide +kernel

private theorem box11663_2_gram91_run : box11663_2_gram89_right.bind (run row11663Orientation.signs 3 0x643232b0b230) = box11663_2_gram91_run0 :=
  box11663_2_gram91_run0_eq

def box11663_2_gram91 : Tree 12 := .close 3 0x643232b0b230
private theorem box11663_2_gram91_checked : box11663_2_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram89_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram91_run (by decide +kernel)

def box11663_2_gram89 : Tree 12 := .split 89 0x42a56384a254a4936493a2934293a392439293426432432084b942a5a490b43090b6a0929041403140214320609890b64293a0739243a3929041403140214320421060984293924390414031402143204210429340314320429343614031432064b9619842936432813282314031b430432042934031432190b642a56493a2934293a3924391932191b8a0b860b892b680b69132813261326130213096b893b892b860b892b6218381b2603282b032b0b280 0 11 (146889239862455) box11663_2_gram90 box11663_2_gram91
private theorem box11663_2_gram89_checked : box11663_2_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram87_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram89_run box11663_2_gram89_left_eq box11663_2_gram89_right_eq box11663_2_gram90_checked box11663_2_gram91_checked

def box11663_2_gram87 : Tree 12 := .split 14 0xb26382b0213032b0b263603232b0b26332b070b360b3b26332b0b130 8 11 (-86682027774671) box11663_2_gram88 box11663_2_gram89
private theorem box11663_2_gram87_checked : box11663_2_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram85_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram87_run box11663_2_gram87_left_eq box11663_2_gram87_right_eq box11663_2_gram88_checked box11663_2_gram89_checked

def box11663_2_gram85 : Tree 12 := .split 3 0x32b0b26332b0 3 11 (86682027774670) box11663_2_gram86 box11663_2_gram87
private theorem box11663_2_gram85_checked : box11663_2_gram85.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram84_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram85_run box11663_2_gram85_left_eq box11663_2_gram85_right_eq box11663_2_gram86_checked box11663_2_gram87_checked

private def box11663_2_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram84_right.bind (run row11663Orientation.signs 9 0xb32032b6b26332b0b23032b6b26332b0b230))).map Grid.toRows)
private def box11663_2_gram92_run0 : Option (Grid 12) := box11663_2_gram92_run0Rows.map Grid.ofRows
private theorem box11663_2_gram92_run0_eq : (box11663_2_gram84_right.bind (run row11663Orientation.signs 9 0xb32032b6b26332b0b23032b6b26332b0b230)) = box11663_2_gram92_run0 := by decide +kernel

private theorem box11663_2_gram92_run : box11663_2_gram84_right.bind (run row11663Orientation.signs 9 0xb32032b6b26332b0b23032b6b26332b0b230) = box11663_2_gram92_run0 :=
  box11663_2_gram92_run0_eq

def box11663_2_gram92 : Tree 12 := .close 9 0xb32032b6b26332b0b23032b6b26332b0b230
private theorem box11663_2_gram92_checked : box11663_2_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram84_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram92_run (by decide +kernel)

def box11663_2_gram84 : Tree 12 := .split 2 0x96b882b6 0 11 (166224890194741) box11663_2_gram85 box11663_2_gram92
private theorem box11663_2_gram84_checked : box11663_2_gram84.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram83_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram84_run box11663_2_gram84_left_eq box11663_2_gram84_right_eq box11663_2_gram85_checked box11663_2_gram92_checked

private def box11663_2_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram83_right.bind (run row11663Orientation.signs 32 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b0636032326096b860b863986098b896b0636032326096b893b863b890b8609893b690b6b89660b3b0636032326096b863b890b8b89660b396b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_2_gram93_run0 : Option (Grid 12) := box11663_2_gram93_run0Rows.map Grid.ofRows
private theorem box11663_2_gram93_run0_eq : (box11663_2_gram83_right.bind (run row11663Orientation.signs 32 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b0636032326096b860b863986098b896b0636032326096b893b863b890b8609893b690b6b89660b3b0636032326096b863b890b8b89660b396b8b89696b8b89696b8)) = box11663_2_gram93_run0 := by decide +kernel

private def box11663_2_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram93_run0.bind (run row11663Orientation.signs 17 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b063))).map Grid.toRows)
private def box11663_2_gram93_run32 : Option (Grid 12) := box11663_2_gram93_run32Rows.map Grid.ofRows
private theorem box11663_2_gram93_run32_eq : (box11663_2_gram93_run0.bind (run row11663Orientation.signs 17 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b063)) = box11663_2_gram93_run32 := by decide +kernel

private theorem box11663_2_gram93_run : box11663_2_gram83_right.bind (run row11663Orientation.signs 49 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b0636032326096b860b863986098b896b0636032326096b893b863b890b8609893b690b6b89660b3b0636032326096b863b890b8b89660b396b8b89696b8b89696b8) = box11663_2_gram93_run32 :=
  run_from_eq row11663Orientation.signs 32 17 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b0636032326096b860b863986098b896b0636032326096b893b863b890b8609893b690b6b89660b3b0636032326096b863b890b8b89660b396b8b89696b8b89696b8 box11663_2_gram93_run0_eq (box11663_2_gram93_run32_eq)

def box11663_2_gram93 : Tree 12 := .close 49 0xb296923132b0b280b2309130213093b832b890b892b682b690b680b6b896b263b0636032326096b860b863986098b896b0636032326096b893b863b890b8609893b690b6b89660b3b0636032326096b863b890b8b89660b396b8b89696b8b89696b8
private theorem box11663_2_gram93_checked : box11663_2_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram83_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram93_run (by decide +kernel)

def box11663_2_gram83 : Tree 12 := .split 1 0x3260 8 11 (-63039195157743) box11663_2_gram84 box11663_2_gram93
private theorem box11663_2_gram83_checked : box11663_2_gram83.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram81_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram83_run box11663_2_gram83_left_eq box11663_2_gram83_right_eq box11663_2_gram84_checked box11663_2_gram93_checked

def box11663_2_gram81 : Tree 12 := .split 1 0xb230 3 11 (63039195157742) box11663_2_gram82 box11663_2_gram83
theorem box11663_2_gram81_checked : box11663_2_gram81.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram53_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram81_run box11663_2_gram81_left_eq box11663_2_gram81_right_eq box11663_2_gram82_checked box11663_2_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
