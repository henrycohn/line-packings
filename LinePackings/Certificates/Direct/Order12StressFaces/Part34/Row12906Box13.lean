module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12906Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12906 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12906_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12906Pattern row12906Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12906_13_start : Option (Grid 12) := box12906_13_startRows.map Grid.ofRows
private theorem box12906_13_start_eq : (some (angleStart row12906Pattern row12906Cuts (208590549928640, 208959985835573))) = box12906_13_start := by decide +kernel

private def box12906_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_start.bind (run row12906Orientation.signs 15 0x2130321042a992a6a29665922130321021303210829561a4a56440312130))).map Grid.toRows)
private def box12906_13_gram0_run0 : Option (Grid 12) := box12906_13_gram0_run0Rows.map Grid.ofRows
private theorem box12906_13_gram0_run0_eq : (box12906_13_start.bind (run row12906Orientation.signs 15 0x2130321042a992a6a29665922130321021303210829561a4a56440312130)) = box12906_13_gram0_run0 := by decide +kernel

private theorem box12906_13_gram0_run : box12906_13_start.bind (run row12906Orientation.signs 15 0x2130321042a992a6a29665922130321021303210829561a4a56440312130) = box12906_13_gram0_run0 :=
  box12906_13_gram0_run0_eq

private def box12906_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram0_run0 0 0 0 6 (118321138968950) false).map Grid.toRows)
private def box12906_13_gram0_left : Option (Grid 12) := box12906_13_gram0_leftRows.map Grid.ofRows
private theorem box12906_13_gram0_left_eq : splitChild? row12906Orientation.signs box12906_13_gram0_run0 0 0 0 6 (118321138968950) false = box12906_13_gram0_left := by decide +kernel

private def box12906_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram0_run0 0 0 0 6 (118321138968950) true).map Grid.toRows)
private def box12906_13_gram0_right : Option (Grid 12) := box12906_13_gram0_rightRows.map Grid.ofRows
private theorem box12906_13_gram0_right_eq : splitChild? row12906Orientation.signs box12906_13_gram0_run0 0 0 0 6 (118321138968950) true = box12906_13_gram0_right := by decide +kernel

private def box12906_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram0_left.bind (run row12906Orientation.signs 2 0x63806120))).map Grid.toRows)
private def box12906_13_gram1_run0 : Option (Grid 12) := box12906_13_gram1_run0Rows.map Grid.ofRows
private theorem box12906_13_gram1_run0_eq : (box12906_13_gram0_left.bind (run row12906Orientation.signs 2 0x63806120)) = box12906_13_gram1_run0 := by decide +kernel

private theorem box12906_13_gram1_run : box12906_13_gram0_left.bind (run row12906Orientation.signs 2 0x63806120) = box12906_13_gram1_run0 :=
  box12906_13_gram1_run0_eq

private def box12906_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram1_run0 0 0 0 4 (101165056679762) false).map Grid.toRows)
private def box12906_13_gram1_left : Option (Grid 12) := box12906_13_gram1_leftRows.map Grid.ofRows
private theorem box12906_13_gram1_left_eq : splitChild? row12906Orientation.signs box12906_13_gram1_run0 0 0 0 4 (101165056679762) false = box12906_13_gram1_left := by decide +kernel

private def box12906_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram1_run0 0 0 0 4 (101165056679762) true).map Grid.toRows)
private def box12906_13_gram1_right : Option (Grid 12) := box12906_13_gram1_rightRows.map Grid.ofRows
private theorem box12906_13_gram1_right_eq : splitChild? row12906Orientation.signs box12906_13_gram1_run0 0 0 0 4 (101165056679762) true = box12906_13_gram1_right := by decide +kernel

private def box12906_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram1_left.bind (run row12906Orientation.signs 16 0x84a6864084a6864084a6864084a6864084a6864084a6864084a6864084a68640))).map Grid.toRows)
private def box12906_13_gram2_run0 : Option (Grid 12) := box12906_13_gram2_run0Rows.map Grid.ofRows
private theorem box12906_13_gram2_run0_eq : (box12906_13_gram1_left.bind (run row12906Orientation.signs 16 0x84a6864084a6864084a6864084a6864084a6864084a6864084a6864084a68640)) = box12906_13_gram2_run0 := by decide +kernel

private theorem box12906_13_gram2_run : box12906_13_gram1_left.bind (run row12906Orientation.signs 16 0x84a6864084a6864084a6864084a6864084a6864084a6864084a6864084a68640) = box12906_13_gram2_run0 :=
  box12906_13_gram2_run0_eq

private def box12906_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram2_run0 0 0 0 6 (73001715535639) false).map Grid.toRows)
private def box12906_13_gram2_left : Option (Grid 12) := box12906_13_gram2_leftRows.map Grid.ofRows
private theorem box12906_13_gram2_left_eq : splitChild? row12906Orientation.signs box12906_13_gram2_run0 0 0 0 6 (73001715535639) false = box12906_13_gram2_left := by decide +kernel

private def box12906_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram2_run0 0 0 0 6 (73001715535639) true).map Grid.toRows)
private def box12906_13_gram2_right : Option (Grid 12) := box12906_13_gram2_rightRows.map Grid.ofRows
private theorem box12906_13_gram2_right_eq : splitChild? row12906Orientation.signs box12906_13_gram2_run0 0 0 0 6 (73001715535639) true = box12906_13_gram2_right := by decide +kernel

private def box12906_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram2_left.bind (run row12906Orientation.signs 2 0x64808460))).map Grid.toRows)
private def box12906_13_gram3_run0 : Option (Grid 12) := box12906_13_gram3_run0Rows.map Grid.ofRows
private theorem box12906_13_gram3_run0_eq : (box12906_13_gram2_left.bind (run row12906Orientation.signs 2 0x64808460)) = box12906_13_gram3_run0 := by decide +kernel

private theorem box12906_13_gram3_run : box12906_13_gram2_left.bind (run row12906Orientation.signs 2 0x64808460) = box12906_13_gram3_run0 :=
  box12906_13_gram3_run0_eq

def box12906_13_gram3 : Tree 12 := .close 2 0x64808460
private theorem box12906_13_gram3_checked : box12906_13_gram3.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram3_run (by decide +kernel)

private def box12906_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram2_right.bind (run row12906Orientation.signs 2 0x63806320))).map Grid.toRows)
private def box12906_13_gram4_run0 : Option (Grid 12) := box12906_13_gram4_run0Rows.map Grid.ofRows
private theorem box12906_13_gram4_run0_eq : (box12906_13_gram2_right.bind (run row12906Orientation.signs 2 0x63806320)) = box12906_13_gram4_run0 := by decide +kernel

private theorem box12906_13_gram4_run : box12906_13_gram2_right.bind (run row12906Orientation.signs 2 0x63806320) = box12906_13_gram4_run0 :=
  box12906_13_gram4_run0_eq

private def box12906_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram4_run0 0 0 0 4 (64423674391045) false).map Grid.toRows)
private def box12906_13_gram4_left : Option (Grid 12) := box12906_13_gram4_leftRows.map Grid.ofRows
private theorem box12906_13_gram4_left_eq : splitChild? row12906Orientation.signs box12906_13_gram4_run0 0 0 0 4 (64423674391045) false = box12906_13_gram4_left := by decide +kernel

private def box12906_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram4_run0 0 0 0 4 (64423674391045) true).map Grid.toRows)
private def box12906_13_gram4_right : Option (Grid 12) := box12906_13_gram4_rightRows.map Grid.ofRows
private theorem box12906_13_gram4_right_eq : splitChild? row12906Orientation.signs box12906_13_gram4_run0 0 0 0 4 (64423674391045) true = box12906_13_gram4_right := by decide +kernel

private def box12906_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram4_left.bind (run row12906Orientation.signs 14 0x32a1a2613261213061203210639893a4a36493648640634021404320))).map Grid.toRows)
private def box12906_13_gram5_run0 : Option (Grid 12) := box12906_13_gram5_run0Rows.map Grid.ofRows
private theorem box12906_13_gram5_run0_eq : (box12906_13_gram4_left.bind (run row12906Orientation.signs 14 0x32a1a2613261213061203210639893a4a36493648640634021404320)) = box12906_13_gram5_run0 := by decide +kernel

private theorem box12906_13_gram5_run : box12906_13_gram4_left.bind (run row12906Orientation.signs 14 0x32a1a2613261213061203210639893a4a36493648640634021404320) = box12906_13_gram5_run0 :=
  box12906_13_gram5_run0_eq

def box12906_13_gram5 : Tree 12 := .close 14 0x32a1a2613261213061203210639893a4a36493648640634021404320
private theorem box12906_13_gram5_checked : box12906_13_gram5.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram5_run (by decide +kernel)

private def box12906_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram4_right.bind (run row12906Orientation.signs 13 0x64104096609490644061904191a690a6a064a063614363404310))).map Grid.toRows)
private def box12906_13_gram6_run0 : Option (Grid 12) := box12906_13_gram6_run0Rows.map Grid.ofRows
private theorem box12906_13_gram6_run0_eq : (box12906_13_gram4_right.bind (run row12906Orientation.signs 13 0x64104096609490644061904191a690a6a064a063614363404310)) = box12906_13_gram6_run0 := by decide +kernel

private theorem box12906_13_gram6_run : box12906_13_gram4_right.bind (run row12906Orientation.signs 13 0x64104096609490644061904191a690a6a064a063614363404310) = box12906_13_gram6_run0 :=
  box12906_13_gram6_run0_eq

def box12906_13_gram6 : Tree 12 := .close 13 0x64104096609490644061904191a690a6a064a063614363404310
private theorem box12906_13_gram6_checked : box12906_13_gram6.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box12906_13_gram6_run (by decide +kernel)

def box12906_13_gram4 : Tree 12 := .split 2 0x63806320 0 4 (64423674391045) box12906_13_gram5 box12906_13_gram6
private theorem box12906_13_gram4_checked : box12906_13_gram4.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram4_run box12906_13_gram4_left_eq box12906_13_gram4_right_eq box12906_13_gram5_checked box12906_13_gram6_checked

def box12906_13_gram2 : Tree 12 := .split 16 0x84a6864084a6864084a6864084a6864084a6864084a6864084a6864084a68640 0 6 (73001715535639) box12906_13_gram3 box12906_13_gram4
private theorem box12906_13_gram2_checked : box12906_13_gram2.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12906_13_gram2_run box12906_13_gram2_left_eq box12906_13_gram2_right_eq box12906_13_gram3_checked box12906_13_gram4_checked

private def box12906_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram1_right.bind (run row12906Orientation.signs 7 0x6431634061404310604140314310))).map Grid.toRows)
private def box12906_13_gram7_run0 : Option (Grid 12) := box12906_13_gram7_run0Rows.map Grid.ofRows
private theorem box12906_13_gram7_run0_eq : (box12906_13_gram1_right.bind (run row12906Orientation.signs 7 0x6431634061404310604140314310)) = box12906_13_gram7_run0 := by decide +kernel

private theorem box12906_13_gram7_run : box12906_13_gram1_right.bind (run row12906Orientation.signs 7 0x6431634061404310604140314310) = box12906_13_gram7_run0 :=
  box12906_13_gram7_run0_eq

def box12906_13_gram7 : Tree 12 := .close 7 0x6431634061404310604140314310
private theorem box12906_13_gram7_checked : box12906_13_gram7.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12906_13_gram7_run (by decide +kernel)

def box12906_13_gram1 : Tree 12 := .split 2 0x63806120 0 4 (101165056679762) box12906_13_gram2 box12906_13_gram7
private theorem box12906_13_gram1_checked : box12906_13_gram1.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12906_13_gram1_run box12906_13_gram1_left_eq box12906_13_gram1_right_eq box12906_13_gram2_checked box12906_13_gram7_checked

private def box12906_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram0_right.bind (run row12906Orientation.signs 1 0x6320))).map Grid.toRows)
private def box12906_13_gram8_run0 : Option (Grid 12) := box12906_13_gram8_run0Rows.map Grid.ofRows
private theorem box12906_13_gram8_run0_eq : (box12906_13_gram0_right.bind (run row12906Orientation.signs 1 0x6320)) = box12906_13_gram8_run0 := by decide +kernel

private theorem box12906_13_gram8_run : box12906_13_gram0_right.bind (run row12906Orientation.signs 1 0x6320) = box12906_13_gram8_run0 :=
  box12906_13_gram8_run0_eq

private def box12906_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram8_run0 0 0 0 4 (101165056679762) false).map Grid.toRows)
private def box12906_13_gram8_left : Option (Grid 12) := box12906_13_gram8_leftRows.map Grid.ofRows
private theorem box12906_13_gram8_left_eq : splitChild? row12906Orientation.signs box12906_13_gram8_run0 0 0 0 4 (101165056679762) false = box12906_13_gram8_left := by decide +kernel

private def box12906_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram8_run0 0 0 0 4 (101165056679762) true).map Grid.toRows)
private def box12906_13_gram8_right : Option (Grid 12) := box12906_13_gram8_rightRows.map Grid.ofRows
private theorem box12906_13_gram8_right_eq : splitChild? row12906Orientation.signs box12906_13_gram8_run0 0 0 0 4 (101165056679762) true = box12906_13_gram8_right := by decide +kernel

private theorem box12906_13_gram9_run : box12906_13_gram8_left.bind (run row12906Orientation.signs 0 0x0) = box12906_13_gram8_left :=
  run_from_zero row12906Orientation.signs 0 box12906_13_gram8_left

private def box12906_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram8_left 0 0 0 6 (163640562402261) false).map Grid.toRows)
private def box12906_13_gram9_left : Option (Grid 12) := box12906_13_gram9_leftRows.map Grid.ofRows
private theorem box12906_13_gram9_left_eq : splitChild? row12906Orientation.signs box12906_13_gram8_left 0 0 0 6 (163640562402261) false = box12906_13_gram9_left := by decide +kernel

private def box12906_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram8_left 0 0 0 6 (163640562402261) true).map Grid.toRows)
private def box12906_13_gram9_right : Option (Grid 12) := box12906_13_gram9_rightRows.map Grid.ofRows
private theorem box12906_13_gram9_right_eq : splitChild? row12906Orientation.signs box12906_13_gram8_left 0 0 0 6 (163640562402261) true = box12906_13_gram9_right := by decide +kernel

private def box12906_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram9_left.bind (run row12906Orientation.signs 2 0x63808640))).map Grid.toRows)
private def box12906_13_gram10_run0 : Option (Grid 12) := box12906_13_gram10_run0Rows.map Grid.ofRows
private theorem box12906_13_gram10_run0_eq : (box12906_13_gram9_left.bind (run row12906Orientation.signs 2 0x63808640)) = box12906_13_gram10_run0 := by decide +kernel

private theorem box12906_13_gram10_run : box12906_13_gram9_left.bind (run row12906Orientation.signs 2 0x63808640) = box12906_13_gram10_run0 :=
  box12906_13_gram10_run0_eq

private def box12906_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram10_run0 0 0 0 4 (64423674391045) false).map Grid.toRows)
private def box12906_13_gram10_left : Option (Grid 12) := box12906_13_gram10_leftRows.map Grid.ofRows
private theorem box12906_13_gram10_left_eq : splitChild? row12906Orientation.signs box12906_13_gram10_run0 0 0 0 4 (64423674391045) false = box12906_13_gram10_left := by decide +kernel

private def box12906_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram10_run0 0 0 0 4 (64423674391045) true).map Grid.toRows)
private def box12906_13_gram10_right : Option (Grid 12) := box12906_13_gram10_rightRows.map Grid.ofRows
private theorem box12906_13_gram10_right_eq : splitChild? row12906Orientation.signs box12906_13_gram10_run0 0 0 0 4 (64423674391045) true = box12906_13_gram10_right := by decide +kernel

private def box12906_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram10_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210))).map Grid.toRows)
private def box12906_13_gram11_run0 : Option (Grid 12) := box12906_13_gram11_run0Rows.map Grid.ofRows
private theorem box12906_13_gram11_run0_eq : (box12906_13_gram10_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210)) = box12906_13_gram11_run0 := by decide +kernel

private theorem box12906_13_gram11_run : box12906_13_gram10_left.bind (run row12906Orientation.signs 8 0x43203210426363403240214043204210) = box12906_13_gram11_run0 :=
  box12906_13_gram11_run0_eq

def box12906_13_gram11 : Tree 12 := .close 8 0x43203210426363403240214043204210
private theorem box12906_13_gram11_checked : box12906_13_gram11.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram11_run (by decide +kernel)

private def box12906_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram10_right.bind (run row12906Orientation.signs 32 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a3614361904163214021849021305320612032105164426321634361326190416321213061203210619491649064216391439043324061209364426363402140213063804260864032404310))).map Grid.toRows)
private def box12906_13_gram12_run0 : Option (Grid 12) := box12906_13_gram12_run0Rows.map Grid.ofRows
private theorem box12906_13_gram12_run0_eq : (box12906_13_gram10_right.bind (run row12906Orientation.signs 32 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a3614361904163214021849021305320612032105164426321634361326190416321213061203210619491649064216391439043324061209364426363402140213063804260864032404310)) = box12906_13_gram12_run0 := by decide +kernel

private def box12906_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram12_run0.bind (run row12906Orientation.signs 32 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a36143619041632140218490))).map Grid.toRows)
private def box12906_13_gram12_run32 : Option (Grid 12) := box12906_13_gram12_run32Rows.map Grid.ofRows
private theorem box12906_13_gram12_run32_eq : (box12906_13_gram12_run0.bind (run row12906Orientation.signs 32 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a36143619041632140218490)) = box12906_13_gram12_run32 := by decide +kernel

private def box12906_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram12_run32.bind (run row12906Orientation.signs 12 0x509885b7879687b597a495a485a475a4a564906474638643))).map Grid.toRows)
private def box12906_13_gram12_run64 : Option (Grid 12) := box12906_13_gram12_run64Rows.map Grid.ofRows
private theorem box12906_13_gram12_run64_eq : (box12906_13_gram12_run32.bind (run row12906Orientation.signs 12 0x509885b7879687b597a495a485a475a4a564906474638643)) = box12906_13_gram12_run64 := by decide +kernel

private theorem box12906_13_gram12_run : box12906_13_gram10_right.bind (run row12906Orientation.signs 76 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a3614361904163214021849021305320612032105164426321634361326190416321213061203210619491649064216391439043324061209364426363402140213063804260864032404310) = box12906_13_gram12_run64 :=
  run_from_eq row12906Orientation.signs 32 44 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a3614361904163214021849021305320612032105164426321634361326190416321213061203210619491649064216391439043324061209364426363402140213063804260864032404310 box12906_13_gram12_run0_eq (run_from_eq row12906Orientation.signs 32 12 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a36143619041632140218490 box12906_13_gram12_run32_eq (box12906_13_gram12_run64_eq))

def box12906_13_gram12 : Tree 12 := .close 76 0x509885b7879687b597a495a485a475a4a564906474638643a54380435342504276a14361652163214021849063402130612042103210a16490644263716321634063804360435142613276a1a3614361904163214021849021305320612032105164426321634361326190416321213061203210619491649064216391439043324061209364426363402140213063804260864032404310
private theorem box12906_13_gram12_checked : box12906_13_gram12.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box12906_13_gram12_run (by decide +kernel)

def box12906_13_gram10 : Tree 12 := .split 2 0x63808640 0 4 (64423674391045) box12906_13_gram11 box12906_13_gram12
private theorem box12906_13_gram10_checked : box12906_13_gram10.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box12906_13_gram10_run box12906_13_gram10_left_eq box12906_13_gram10_right_eq box12906_13_gram11_checked box12906_13_gram12_checked

private def box12906_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram9_right.bind (run row12906Orientation.signs 2 0x50626320))).map Grid.toRows)
private def box12906_13_gram13_run0 : Option (Grid 12) := box12906_13_gram13_run0Rows.map Grid.ofRows
private theorem box12906_13_gram13_run0_eq : (box12906_13_gram9_right.bind (run row12906Orientation.signs 2 0x50626320)) = box12906_13_gram13_run0 := by decide +kernel

private theorem box12906_13_gram13_run : box12906_13_gram9_right.bind (run row12906Orientation.signs 2 0x50626320) = box12906_13_gram13_run0 :=
  box12906_13_gram13_run0_eq

private def box12906_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram13_run0 0 0 0 4 (64423674391045) false).map Grid.toRows)
private def box12906_13_gram13_left : Option (Grid 12) := box12906_13_gram13_leftRows.map Grid.ofRows
private theorem box12906_13_gram13_left_eq : splitChild? row12906Orientation.signs box12906_13_gram13_run0 0 0 0 4 (64423674391045) false = box12906_13_gram13_left := by decide +kernel

private def box12906_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram13_run0 0 0 0 4 (64423674391045) true).map Grid.toRows)
private def box12906_13_gram13_right : Option (Grid 12) := box12906_13_gram13_rightRows.map Grid.ofRows
private theorem box12906_13_gram13_right_eq : splitChild? row12906Orientation.signs box12906_13_gram13_run0 0 0 0 4 (64423674391045) true = box12906_13_gram13_right := by decide +kernel

private def box12906_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram13_left.bind (run row12906Orientation.signs 10 0x4210426363402130432032106394426021404320))).map Grid.toRows)
private def box12906_13_gram14_run0 : Option (Grid 12) := box12906_13_gram14_run0Rows.map Grid.ofRows
private theorem box12906_13_gram14_run0_eq : (box12906_13_gram13_left.bind (run row12906Orientation.signs 10 0x4210426363402130432032106394426021404320)) = box12906_13_gram14_run0 := by decide +kernel

private theorem box12906_13_gram14_run : box12906_13_gram13_left.bind (run row12906Orientation.signs 10 0x4210426363402130432032106394426021404320) = box12906_13_gram14_run0 :=
  box12906_13_gram14_run0_eq

def box12906_13_gram14 : Tree 12 := .close 10 0x4210426363402130432032106394426021404320
private theorem box12906_13_gram14_checked : box12906_13_gram14.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram14_run (by decide +kernel)

private def box12906_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram13_right.bind (run row12906Orientation.signs 4 0x5320639432404310))).map Grid.toRows)
private def box12906_13_gram15_run0 : Option (Grid 12) := box12906_13_gram15_run0Rows.map Grid.ofRows
private theorem box12906_13_gram15_run0_eq : (box12906_13_gram13_right.bind (run row12906Orientation.signs 4 0x5320639432404310)) = box12906_13_gram15_run0 := by decide +kernel

private theorem box12906_13_gram15_run : box12906_13_gram13_right.bind (run row12906Orientation.signs 4 0x5320639432404310) = box12906_13_gram15_run0 :=
  box12906_13_gram15_run0_eq

private def box12906_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram15_run0 0 0 0 6 (186300274118917) false).map Grid.toRows)
private def box12906_13_gram15_left : Option (Grid 12) := box12906_13_gram15_leftRows.map Grid.ofRows
private theorem box12906_13_gram15_left_eq : splitChild? row12906Orientation.signs box12906_13_gram15_run0 0 0 0 6 (186300274118917) false = box12906_13_gram15_left := by decide +kernel

private def box12906_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram15_run0 0 0 0 6 (186300274118917) true).map Grid.toRows)
private def box12906_13_gram15_right : Option (Grid 12) := box12906_13_gram15_rightRows.map Grid.ofRows
private theorem box12906_13_gram15_right_eq : splitChild? row12906Orientation.signs box12906_13_gram15_run0 0 0 0 6 (186300274118917) true = box12906_13_gram15_right := by decide +kernel

private def box12906_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram15_left.bind (run row12906Orientation.signs 32 0xa364426370635042613276a12140213043204210321042636132214021304320321042632130432032102140213032104263213043203210426321402130612032109064426332402140213090a6a0644263a0626340))).map Grid.toRows)
private def box12906_13_gram16_run0 : Option (Grid 12) := box12906_13_gram16_run0Rows.map Grid.ofRows
private theorem box12906_13_gram16_run0_eq : (box12906_13_gram15_left.bind (run row12906Orientation.signs 32 0xa364426370635042613276a12140213043204210321042636132214021304320321042632130432032102140213032104263213043203210426321402130612032109064426332402140213090a6a0644263a0626340)) = box12906_13_gram16_run0 := by decide +kernel

private def box12906_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram16_run0.bind (run row12906Orientation.signs 11 0xa364426370635042613276a121402130432042103210))).map Grid.toRows)
private def box12906_13_gram16_run32 : Option (Grid 12) := box12906_13_gram16_run32Rows.map Grid.ofRows
private theorem box12906_13_gram16_run32_eq : (box12906_13_gram16_run0.bind (run row12906Orientation.signs 11 0xa364426370635042613276a121402130432042103210)) = box12906_13_gram16_run32 := by decide +kernel

private theorem box12906_13_gram16_run : box12906_13_gram15_left.bind (run row12906Orientation.signs 43 0xa364426370635042613276a12140213043204210321042636132214021304320321042632130432032102140213032104263213043203210426321402130612032109064426332402140213090a6a0644263a0626340) = box12906_13_gram16_run32 :=
  run_from_eq row12906Orientation.signs 32 11 0xa364426370635042613276a12140213043204210321042636132214021304320321042632130432032102140213032104263213043203210426321402130612032109064426332402140213090a6a0644263a0626340 box12906_13_gram16_run0_eq (box12906_13_gram16_run32_eq)

private def box12906_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram16_run32 0 0 0 4 (82794365535403) false).map Grid.toRows)
private def box12906_13_gram16_left : Option (Grid 12) := box12906_13_gram16_leftRows.map Grid.ofRows
private theorem box12906_13_gram16_left_eq : splitChild? row12906Orientation.signs box12906_13_gram16_run32 0 0 0 4 (82794365535403) false = box12906_13_gram16_left := by decide +kernel

private def box12906_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram16_run32 0 0 0 4 (82794365535403) true).map Grid.toRows)
private def box12906_13_gram16_right : Option (Grid 12) := box12906_13_gram16_rightRows.map Grid.ofRows
private theorem box12906_13_gram16_right_eq : splitChild? row12906Orientation.signs box12906_13_gram16_run32 0 0 0 4 (82794365535403) true = box12906_13_gram16_right := by decide +kernel

private def box12906_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram16_left.bind (run row12906Orientation.signs 3 0x643263404210))).map Grid.toRows)
private def box12906_13_gram17_run0 : Option (Grid 12) := box12906_13_gram17_run0Rows.map Grid.ofRows
private theorem box12906_13_gram17_run0_eq : (box12906_13_gram16_left.bind (run row12906Orientation.signs 3 0x643263404210)) = box12906_13_gram17_run0 := by decide +kernel

private theorem box12906_13_gram17_run : box12906_13_gram16_left.bind (run row12906Orientation.signs 3 0x643263404210) = box12906_13_gram17_run0 :=
  box12906_13_gram17_run0_eq

def box12906_13_gram17 : Tree 12 := .close 3 0x643263404210
private theorem box12906_13_gram17_checked : box12906_13_gram17.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram17_run (by decide +kernel)

private def box12906_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram16_right.bind (run row12906Orientation.signs 32 0x20644253321053a775a4a5647463653276a121306120321053a7a5647163a5435342653276a17590214021306120321053a7a3649064426371637063a543504276a175906340534021402130431042103210))).map Grid.toRows)
private def box12906_13_gram18_run0 : Option (Grid 12) := box12906_13_gram18_run0Rows.map Grid.ofRows
private theorem box12906_13_gram18_run0_eq : (box12906_13_gram16_right.bind (run row12906Orientation.signs 32 0x20644253321053a775a4a5647463653276a121306120321053a7a5647163a5435342653276a17590214021306120321053a7a3649064426371637063a543504276a175906340534021402130431042103210)) = box12906_13_gram18_run0 := by decide +kernel

private def box12906_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram18_run0.bind (run row12906Orientation.signs 9 0x20644253321053a775a4a5647463653276a1))).map Grid.toRows)
private def box12906_13_gram18_run32 : Option (Grid 12) := box12906_13_gram18_run32Rows.map Grid.ofRows
private theorem box12906_13_gram18_run32_eq : (box12906_13_gram18_run0.bind (run row12906Orientation.signs 9 0x20644253321053a775a4a5647463653276a1)) = box12906_13_gram18_run32 := by decide +kernel

private theorem box12906_13_gram18_run : box12906_13_gram16_right.bind (run row12906Orientation.signs 41 0x20644253321053a775a4a5647463653276a121306120321053a7a5647163a5435342653276a17590214021306120321053a7a3649064426371637063a543504276a175906340534021402130431042103210) = box12906_13_gram18_run32 :=
  run_from_eq row12906Orientation.signs 32 9 0x20644253321053a775a4a5647463653276a121306120321053a7a5647163a5435342653276a17590214021306120321053a7a3649064426371637063a543504276a175906340534021402130431042103210 box12906_13_gram18_run0_eq (box12906_13_gram18_run32_eq)

def box12906_13_gram18 : Tree 12 := .close 41 0x20644253321053a775a4a5647463653276a121306120321053a7a5647163a5435342653276a17590214021306120321053a7a3649064426371637063a543504276a175906340534021402130431042103210
private theorem box12906_13_gram18_checked : box12906_13_gram18.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box12906_13_gram18_run (by decide +kernel)

def box12906_13_gram16 : Tree 12 := .split 43 0xa364426370635042613276a12140213043204210321042636132214021304320321042632130432032102140213032104263213043203210426321402130612032109064426332402140213090a6a0644263a0626340 0 4 (82794365535403) box12906_13_gram17 box12906_13_gram18
private theorem box12906_13_gram16_checked : box12906_13_gram16.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram15_left = true :=
  Tree.checkToFrom_split_eq box12906_13_gram16_run box12906_13_gram16_left_eq box12906_13_gram16_right_eq box12906_13_gram17_checked box12906_13_gram18_checked

private def box12906_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram15_right.bind (run row12906Orientation.signs 3 0x213053646320))).map Grid.toRows)
private def box12906_13_gram19_run0 : Option (Grid 12) := box12906_13_gram19_run0Rows.map Grid.ofRows
private theorem box12906_13_gram19_run0_eq : (box12906_13_gram15_right.bind (run row12906Orientation.signs 3 0x213053646320)) = box12906_13_gram19_run0 := by decide +kernel

private theorem box12906_13_gram19_run : box12906_13_gram15_right.bind (run row12906Orientation.signs 3 0x213053646320) = box12906_13_gram19_run0 :=
  box12906_13_gram19_run0_eq

private def box12906_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram19_run0 0 0 0 4 (82794365535403) false).map Grid.toRows)
private def box12906_13_gram19_left : Option (Grid 12) := box12906_13_gram19_leftRows.map Grid.ofRows
private theorem box12906_13_gram19_left_eq : splitChild? row12906Orientation.signs box12906_13_gram19_run0 0 0 0 4 (82794365535403) false = box12906_13_gram19_left := by decide +kernel

private def box12906_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram19_run0 0 0 0 4 (82794365535403) true).map Grid.toRows)
private def box12906_13_gram19_right : Option (Grid 12) := box12906_13_gram19_rightRows.map Grid.ofRows
private theorem box12906_13_gram19_right_eq : splitChild? row12906Orientation.signs box12906_13_gram19_run0 0 0 0 4 (82794365535403) true = box12906_13_gram19_right := by decide +kernel

private def box12906_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram19_left.bind (run row12906Orientation.signs 12 0x432032104263634021404320426360326340324043104210))).map Grid.toRows)
private def box12906_13_gram20_run0 : Option (Grid 12) := box12906_13_gram20_run0Rows.map Grid.ofRows
private theorem box12906_13_gram20_run0_eq : (box12906_13_gram19_left.bind (run row12906Orientation.signs 12 0x432032104263634021404320426360326340324043104210)) = box12906_13_gram20_run0 := by decide +kernel

private theorem box12906_13_gram20_run : box12906_13_gram19_left.bind (run row12906Orientation.signs 12 0x432032104263634021404320426360326340324043104210) = box12906_13_gram20_run0 :=
  box12906_13_gram20_run0_eq

def box12906_13_gram20 : Tree 12 := .close 12 0x432032104263634021404320426360326340324043104210
private theorem box12906_13_gram20_checked : box12906_13_gram20.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram20_run (by decide +kernel)

private def box12906_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram19_right.bind (run row12906Orientation.signs 19 0x2130804350626532849032404210709321309364906442639143904380436340324043104210))).map Grid.toRows)
private def box12906_13_gram21_run0 : Option (Grid 12) := box12906_13_gram21_run0Rows.map Grid.ofRows
private theorem box12906_13_gram21_run0_eq : (box12906_13_gram19_right.bind (run row12906Orientation.signs 19 0x2130804350626532849032404210709321309364906442639143904380436340324043104210)) = box12906_13_gram21_run0 := by decide +kernel

private theorem box12906_13_gram21_run : box12906_13_gram19_right.bind (run row12906Orientation.signs 19 0x2130804350626532849032404210709321309364906442639143904380436340324043104210) = box12906_13_gram21_run0 :=
  box12906_13_gram21_run0_eq

private def box12906_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram21_run0 0 0 0 6 (197630129977245) false).map Grid.toRows)
private def box12906_13_gram21_left : Option (Grid 12) := box12906_13_gram21_leftRows.map Grid.ofRows
private theorem box12906_13_gram21_left_eq : splitChild? row12906Orientation.signs box12906_13_gram21_run0 0 0 0 6 (197630129977245) false = box12906_13_gram21_left := by decide +kernel

private def box12906_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram21_run0 0 0 0 6 (197630129977245) true).map Grid.toRows)
private def box12906_13_gram21_right : Option (Grid 12) := box12906_13_gram21_rightRows.map Grid.ofRows
private theorem box12906_13_gram21_right_eq : splitChild? row12906Orientation.signs box12906_13_gram21_run0 0 0 0 6 (197630129977245) true = box12906_13_gram21_right := by decide +kernel

private def box12906_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram21_left.bind (run row12906Orientation.signs 32 0xa57175b885b787b585a475a4a56451647463653276a187905340321053a7709595a475a4a194a564916474637063a5435042653276a1849053403240214061302130a194a364916490644263504242606340324061304210))).map Grid.toRows)
private def box12906_13_gram22_run0 : Option (Grid 12) := box12906_13_gram22_run0Rows.map Grid.ofRows
private theorem box12906_13_gram22_run0_eq : (box12906_13_gram21_left.bind (run row12906Orientation.signs 32 0xa57175b885b787b585a475a4a56451647463653276a187905340321053a7709595a475a4a194a564916474637063a5435042653276a1849053403240214061302130a194a364916490644263504242606340324061304210)) = box12906_13_gram22_run0 := by decide +kernel

private def box12906_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram22_run0.bind (run row12906Orientation.signs 12 0xa57175b885b787b585a475a4a56451647463653276a18790))).map Grid.toRows)
private def box12906_13_gram22_run32 : Option (Grid 12) := box12906_13_gram22_run32Rows.map Grid.ofRows
private theorem box12906_13_gram22_run32_eq : (box12906_13_gram22_run0.bind (run row12906Orientation.signs 12 0xa57175b885b787b585a475a4a56451647463653276a18790)) = box12906_13_gram22_run32 := by decide +kernel

private theorem box12906_13_gram22_run : box12906_13_gram21_left.bind (run row12906Orientation.signs 44 0xa57175b885b787b585a475a4a56451647463653276a187905340321053a7709595a475a4a194a564916474637063a5435042653276a1849053403240214061302130a194a364916490644263504242606340324061304210) = box12906_13_gram22_run32 :=
  run_from_eq row12906Orientation.signs 32 12 0xa57175b885b787b585a475a4a56451647463653276a187905340321053a7709595a475a4a194a564916474637063a5435042653276a1849053403240214061302130a194a364916490644263504242606340324061304210 box12906_13_gram22_run0_eq (box12906_13_gram22_run32_eq)

def box12906_13_gram22 : Tree 12 := .close 44 0xa57175b885b787b585a475a4a56451647463653276a187905340321053a7709595a475a4a194a564916474637063a5435042653276a1849053403240214061302130a194a364916490644263504242606340324061304210
private theorem box12906_13_gram22_checked : box12906_13_gram22.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram22_run (by decide +kernel)

private def box12906_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram21_right.bind (run row12906Orientation.signs 29 0x20644253324053a775a4a56442536532534053a775a4a5647463a5435062653276a15397a1949564a36493645364916465327590534061306320))).map Grid.toRows)
private def box12906_13_gram23_run0 : Option (Grid 12) := box12906_13_gram23_run0Rows.map Grid.ofRows
private theorem box12906_13_gram23_run0_eq : (box12906_13_gram21_right.bind (run row12906Orientation.signs 29 0x20644253324053a775a4a56442536532534053a775a4a5647463a5435062653276a15397a1949564a36493645364916465327590534061306320)) = box12906_13_gram23_run0 := by decide +kernel

private theorem box12906_13_gram23_run : box12906_13_gram21_right.bind (run row12906Orientation.signs 29 0x20644253324053a775a4a56442536532534053a775a4a5647463a5435062653276a15397a1949564a36493645364916465327590534061306320) = box12906_13_gram23_run0 :=
  box12906_13_gram23_run0_eq

def box12906_13_gram23 : Tree 12 := .close 29 0x20644253324053a775a4a56442536532534053a775a4a5647463a5435062653276a15397a1949564a36493645364916465327590534061306320
private theorem box12906_13_gram23_checked : box12906_13_gram23.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box12906_13_gram23_run (by decide +kernel)

def box12906_13_gram21 : Tree 12 := .split 19 0x2130804350626532849032404210709321309364906442639143904380436340324043104210 0 6 (197630129977245) box12906_13_gram22 box12906_13_gram23
private theorem box12906_13_gram21_checked : box12906_13_gram21.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram21_run box12906_13_gram21_left_eq box12906_13_gram21_right_eq box12906_13_gram22_checked box12906_13_gram23_checked

def box12906_13_gram19 : Tree 12 := .split 3 0x213053646320 0 4 (82794365535403) box12906_13_gram20 box12906_13_gram21
private theorem box12906_13_gram19_checked : box12906_13_gram19.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram15_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram19_run box12906_13_gram19_left_eq box12906_13_gram19_right_eq box12906_13_gram20_checked box12906_13_gram21_checked

def box12906_13_gram15 : Tree 12 := .split 4 0x5320639432404310 0 6 (186300274118917) box12906_13_gram16 box12906_13_gram19
private theorem box12906_13_gram15_checked : box12906_13_gram15.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram15_run box12906_13_gram15_left_eq box12906_13_gram15_right_eq box12906_13_gram16_checked box12906_13_gram19_checked

def box12906_13_gram13 : Tree 12 := .split 2 0x50626320 0 4 (64423674391045) box12906_13_gram14 box12906_13_gram15
private theorem box12906_13_gram13_checked : box12906_13_gram13.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram13_run box12906_13_gram13_left_eq box12906_13_gram13_right_eq box12906_13_gram14_checked box12906_13_gram15_checked

def box12906_13_gram9 : Tree 12 := .split 0 0x0 0 6 (163640562402261) box12906_13_gram10 box12906_13_gram13
private theorem box12906_13_gram9_checked : box12906_13_gram9.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box12906_13_gram9_run box12906_13_gram9_left_eq box12906_13_gram9_right_eq box12906_13_gram10_checked box12906_13_gram13_checked

private def box12906_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram8_right.bind (run row12906Orientation.signs 32 0xa3946394a1946194a09460949064426380435042904140318490934063403240914021304310421042638043904140318490634032402130431042104031324021304310421063949064426380436592536240318490934063403240213043104210639460949041403193403240213043104210516490439041403193403240213043109143403132404310906440314310a06440314310))).map Grid.toRows)
private def box12906_13_gram24_run0 : Option (Grid 12) := box12906_13_gram24_run0Rows.map Grid.ofRows
private theorem box12906_13_gram24_run0_eq : (box12906_13_gram8_right.bind (run row12906Orientation.signs 32 0xa3946394a1946194a09460949064426380435042904140318490934063403240914021304310421042638043904140318490634032402130431042104031324021304310421063949064426380436592536240318490934063403240213043104210639460949041403193403240213043104210516490439041403193403240213043109143403132404310906440314310a06440314310)) = box12906_13_gram24_run0 := by decide +kernel

private def box12906_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram24_run0.bind (run row12906Orientation.signs 32 0xa3946394a1946194a094609490644263804350429041403184909340634032409140213043104210426380439041403184906340324021304310421040313240213043104210639490644263804365925362403184909340))).map Grid.toRows)
private def box12906_13_gram24_run32 : Option (Grid 12) := box12906_13_gram24_run32Rows.map Grid.ofRows
private theorem box12906_13_gram24_run32_eq : (box12906_13_gram24_run0.bind (run row12906Orientation.signs 32 0xa3946394a1946194a094609490644263804350429041403184909340634032409140213043104210426380439041403184906340324021304310421040313240213043104210639490644263804365925362403184909340)) = box12906_13_gram24_run32 := by decide +kernel

private def box12906_13_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram24_run32.bind (run row12906Orientation.signs 12 0xa3946394a1946194a0946094906442638043504290414031))).map Grid.toRows)
private def box12906_13_gram24_run64 : Option (Grid 12) := box12906_13_gram24_run64Rows.map Grid.ofRows
private theorem box12906_13_gram24_run64_eq : (box12906_13_gram24_run32.bind (run row12906Orientation.signs 12 0xa3946394a1946194a0946094906442638043504290414031)) = box12906_13_gram24_run64 := by decide +kernel

private theorem box12906_13_gram24_run : box12906_13_gram8_right.bind (run row12906Orientation.signs 76 0xa3946394a1946194a09460949064426380435042904140318490934063403240914021304310421042638043904140318490634032402130431042104031324021304310421063949064426380436592536240318490934063403240213043104210639460949041403193403240213043104210516490439041403193403240213043109143403132404310906440314310a06440314310) = box12906_13_gram24_run64 :=
  run_from_eq row12906Orientation.signs 32 44 0xa3946394a1946194a09460949064426380435042904140318490934063403240914021304310421042638043904140318490634032402130431042104031324021304310421063949064426380436592536240318490934063403240213043104210639460949041403193403240213043104210516490439041403193403240213043109143403132404310906440314310a06440314310 box12906_13_gram24_run0_eq (run_from_eq row12906Orientation.signs 32 12 0xa3946394a1946194a094609490644263804350429041403184909340634032409140213043104210426380439041403184906340324021304310421040313240213043104210639490644263804365925362403184909340 box12906_13_gram24_run32_eq (box12906_13_gram24_run64_eq))

private def box12906_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram24_run64 0 0 0 6 (169925529115251) false).map Grid.toRows)
private def box12906_13_gram24_left : Option (Grid 12) := box12906_13_gram24_leftRows.map Grid.ofRows
private theorem box12906_13_gram24_left_eq : splitChild? row12906Orientation.signs box12906_13_gram24_run64 0 0 0 6 (169925529115251) false = box12906_13_gram24_left := by decide +kernel

private def box12906_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12906Orientation.signs box12906_13_gram24_run64 0 0 0 6 (169925529115251) true).map Grid.toRows)
private def box12906_13_gram24_right : Option (Grid 12) := box12906_13_gram24_rightRows.map Grid.ofRows
private theorem box12906_13_gram24_right_eq : splitChild? row12906Orientation.signs box12906_13_gram24_run64 0 0 0 6 (169925529115251) true = box12906_13_gram24_right := by decide +kernel

private def box12906_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram24_left.bind (run row12906Orientation.signs 32 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8729575a4a394a194916451649064746392637263426371632163a5438043534276a1426190416041403165218490934063403240614051402140213043104210))).map Grid.toRows)
private def box12906_13_gram25_run0 : Option (Grid 12) := box12906_13_gram25_run0Rows.map Grid.ofRows
private theorem box12906_13_gram25_run0_eq : (box12906_13_gram24_left.bind (run row12906Orientation.signs 32 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8729575a4a394a194916451649064746392637263426371632163a5438043534276a1426190416041403165218490934063403240614051402140213043104210)) = box12906_13_gram25_run0 := by decide +kernel

private def box12906_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram25_run0.bind (run row12906Orientation.signs 28 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8))).map Grid.toRows)
private def box12906_13_gram25_run32 : Option (Grid 12) := box12906_13_gram25_run32Rows.map Grid.ofRows
private theorem box12906_13_gram25_run32_eq : (box12906_13_gram25_run0.bind (run row12906Orientation.signs 28 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8)) = box12906_13_gram25_run32 := by decide +kernel

private theorem box12906_13_gram25_run : box12906_13_gram24_left.bind (run row12906Orientation.signs 60 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8729575a4a394a194916451649064746392637263426371632163a5438043534276a1426190416041403165218490934063403240614051402140213043104210) = box12906_13_gram25_run32 :=
  run_from_eq row12906Orientation.signs 32 28 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8729575a4a394a194916451649064746392637263426371632163a5438043534276a1426190416041403165218490934063403240614051402140213043104210 box12906_13_gram25_run0_eq (box12906_13_gram25_run32_eq)

def box12906_13_gram25 : Tree 12 := .close 60 0x42b5b285b27585a475a4a5647254b4836573b2737563746372634263534276a165218490634082403240614021402130632043103210b3a8729575a4a394a194916451649064746392637263426371632163a5438043534276a1426190416041403165218490934063403240614051402140213043104210
private theorem box12906_13_gram25_checked : box12906_13_gram25.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box12906_13_gram25_run (by decide +kernel)

private def box12906_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram24_right.bind (run row12906Orientation.signs 32 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062653240317590534053a795a4a094a564906470a375934263a5435062653275906340534032406140a39493645364a06470a34263506221402130632043104210))).map Grid.toRows)
private def box12906_13_gram26_run0 : Option (Grid 12) := box12906_13_gram26_run0Rows.map Grid.ofRows
private theorem box12906_13_gram26_run0_eq : (box12906_13_gram24_right.bind (run row12906Orientation.signs 32 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062653240317590534053a795a4a094a564906470a375934263a5435062653275906340534032406140a39493645364a06470a34263506221402130632043104210)) = box12906_13_gram26_run0 := by decide +kernel

private def box12906_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram26_run0.bind (run row12906Orientation.signs 32 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062))).map Grid.toRows)
private def box12906_13_gram26_run32 : Option (Grid 12) := box12906_13_gram26_run32Rows.map Grid.ofRows
private theorem box12906_13_gram26_run32_eq : (box12906_13_gram26_run0.bind (run row12906Orientation.signs 32 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062)) = box12906_13_gram26_run32 := by decide +kernel

private def box12906_13_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12906_13_gram26_run32.bind (run row12906Orientation.signs 6 0x5432324042a953a792a6a296))).map Grid.toRows)
private def box12906_13_gram26_run64 : Option (Grid 12) := box12906_13_gram26_run64Rows.map Grid.ofRows
private theorem box12906_13_gram26_run64_eq : (box12906_13_gram26_run32.bind (run row12906Orientation.signs 6 0x5432324042a953a792a6a296)) = box12906_13_gram26_run64 := by decide +kernel

private theorem box12906_13_gram26_run : box12906_13_gram24_right.bind (run row12906Orientation.signs 70 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062653240317590534053a795a4a094a564906470a375934263a5435062653275906340534032406140a39493645364a06470a34263506221402130632043104210) = box12906_13_gram26_run64 :=
  run_from_eq row12906Orientation.signs 32 38 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062653240317590534053a795a4a094a564906470a375934263a5435062653275906340534032406140a39493645364a06470a34263506221402130632043104210 box12906_13_gram26_run0_eq (run_from_eq row12906Orientation.signs 32 6 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062 box12906_13_gram26_run32_eq (box12906_13_gram26_run64_eq))

def box12906_13_gram26 : Tree 12 := .close 70 0x5432324042a953a792a6a29675a4a394a56493649264746342634253924363426532324053a792a6a5644253653276a1a26175905340324021304310421053a795a4a194a564916470a35062653240317590534053a795a4a094a564906470a375934263a5435062653275906340534032406140a39493645364a06470a34263506221402130632043104210
private theorem box12906_13_gram26_checked : box12906_13_gram26.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box12906_13_gram26_run (by decide +kernel)

def box12906_13_gram24 : Tree 12 := .split 76 0xa3946394a1946194a09460949064426380435042904140318490934063403240914021304310421042638043904140318490634032402130431042104031324021304310421063949064426380436592536240318490934063403240213043104210639460949041403193403240213043104210516490439041403193403240213043109143403132404310906440314310a06440314310 0 6 (169925529115251) box12906_13_gram25 box12906_13_gram26
private theorem box12906_13_gram24_checked : box12906_13_gram24.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram24_run box12906_13_gram24_left_eq box12906_13_gram24_right_eq box12906_13_gram25_checked box12906_13_gram26_checked

def box12906_13_gram8 : Tree 12 := .split 1 0x6320 0 4 (101165056679762) box12906_13_gram9 box12906_13_gram24
private theorem box12906_13_gram8_checked : box12906_13_gram8.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box12906_13_gram8_run box12906_13_gram8_left_eq box12906_13_gram8_right_eq box12906_13_gram9_checked box12906_13_gram24_checked

def box12906_13_gram0 : Tree 12 := .split 15 0x2130321042a992a6a29665922130321021303210829561a4a56440312130 0 6 (118321138968950) box12906_13_gram1 box12906_13_gram8
private theorem box12906_13_gram0_checked : box12906_13_gram0.checkToFrom row12906Orientation.signs (fun _ => false) box12906_13_start = true :=
  Tree.checkToFrom_split_eq box12906_13_gram0_run box12906_13_gram0_left_eq box12906_13_gram0_right_eq box12906_13_gram1_checked box12906_13_gram8_checked

def box12906_13 : CoherenceTree 12 := .box box12906_13_gram0

theorem box12906_13_checked : box12906_13.withAngles row12906Pattern row12906Orientation.signs row12906Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12906Pattern) (s := row12906Orientation.signs) (cuts := row12906Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12906_13_gram0)
    box12906_13_start_eq box12906_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
