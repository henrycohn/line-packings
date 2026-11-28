module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row24044Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 24044 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box24044_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row24044Pattern row24044Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box24044_9_start : Option (Grid 12) := box24044_9_startRows.map Grid.ofRows
private theorem box24044_9_start_eq : (some (angleStart row24044Pattern row24044Cuts (209329421742506, 209698857649439))) = box24044_9_start := by decide +kernel

private def box24044_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_start.bind (run row24044Orientation.signs 8 0x8051502121303210a87585b1b0412140))).map Grid.toRows)
private def box24044_9_gram0_run0 : Option (Grid 12) := box24044_9_gram0_run0Rows.map Grid.ofRows
private theorem box24044_9_gram0_run0_eq : (box24044_9_start.bind (run row24044Orientation.signs 8 0x8051502121303210a87585b1b0412140)) = box24044_9_gram0_run0 := by decide +kernel

private theorem box24044_9_gram0_run : box24044_9_start.bind (run row24044Orientation.signs 8 0x8051502121303210a87585b1b0412140) = box24044_9_gram0_run0 :=
  box24044_9_gram0_run0_eq

private def box24044_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram0_run0 0 0 3 11 (-120130326154887) false).map Grid.toRows)
private def box24044_9_gram0_left : Option (Grid 12) := box24044_9_gram0_leftRows.map Grid.ofRows
private theorem box24044_9_gram0_left_eq : splitChild? row24044Orientation.signs box24044_9_gram0_run0 0 0 3 11 (-120130326154887) false = box24044_9_gram0_left := by decide +kernel

private def box24044_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram0_run0 0 0 3 11 (-120130326154887) true).map Grid.toRows)
private def box24044_9_gram0_right : Option (Grid 12) := box24044_9_gram0_rightRows.map Grid.ofRows
private theorem box24044_9_gram0_right_eq : splitChild? row24044Orientation.signs box24044_9_gram0_run0 0 0 3 11 (-120130326154887) true = box24044_9_gram0_right := by decide +kernel

private def box24044_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram0_left.bind (run row24044Orientation.signs 3 0x53b1b0314321))).map Grid.toRows)
private def box24044_9_gram1_run0 : Option (Grid 12) := box24044_9_gram1_run0Rows.map Grid.ofRows
private theorem box24044_9_gram1_run0_eq : (box24044_9_gram0_left.bind (run row24044Orientation.signs 3 0x53b1b0314321)) = box24044_9_gram1_run0 := by decide +kernel

private theorem box24044_9_gram1_run : box24044_9_gram0_left.bind (run row24044Orientation.signs 3 0x53b1b0314321) = box24044_9_gram1_run0 :=
  box24044_9_gram1_run0_eq

private def box24044_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram1_run0 0 0 3 11 (-136130291919438) false).map Grid.toRows)
private def box24044_9_gram1_left : Option (Grid 12) := box24044_9_gram1_leftRows.map Grid.ofRows
private theorem box24044_9_gram1_left_eq : splitChild? row24044Orientation.signs box24044_9_gram1_run0 0 0 3 11 (-136130291919438) false = box24044_9_gram1_left := by decide +kernel

private def box24044_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram1_run0 0 0 3 11 (-136130291919438) true).map Grid.toRows)
private def box24044_9_gram1_right : Option (Grid 12) := box24044_9_gram1_rightRows.map Grid.ofRows
private theorem box24044_9_gram1_right_eq : splitChild? row24044Orientation.signs box24044_9_gram1_run0 0 0 3 11 (-136130291919438) true = box24044_9_gram1_right := by decide +kernel

private def box24044_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram1_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_9_gram2_run0 : Option (Grid 12) := box24044_9_gram2_run0Rows.map Grid.ofRows
private theorem box24044_9_gram2_run0_eq : (box24044_9_gram1_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_9_gram2_run0 := by decide +kernel

private theorem box24044_9_gram2_run : box24044_9_gram1_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_9_gram2_run0 :=
  box24044_9_gram2_run0_eq

def box24044_9_gram2 : Tree 12 := .close 1 0xb031
private theorem box24044_9_gram2_checked : box24044_9_gram2.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box24044_9_gram2_run (by decide +kernel)

private def box24044_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram1_right.bind (run row24044Orientation.signs 4 0x9543432121303240))).map Grid.toRows)
private def box24044_9_gram3_run0 : Option (Grid 12) := box24044_9_gram3_run0Rows.map Grid.ofRows
private theorem box24044_9_gram3_run0_eq : (box24044_9_gram1_right.bind (run row24044Orientation.signs 4 0x9543432121303240)) = box24044_9_gram3_run0 := by decide +kernel

private theorem box24044_9_gram3_run : box24044_9_gram1_right.bind (run row24044Orientation.signs 4 0x9543432121303240) = box24044_9_gram3_run0 :=
  box24044_9_gram3_run0_eq

private def box24044_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram3_run0 0 0 3 11 (-128130309037163) false).map Grid.toRows)
private def box24044_9_gram3_left : Option (Grid 12) := box24044_9_gram3_leftRows.map Grid.ofRows
private theorem box24044_9_gram3_left_eq : splitChild? row24044Orientation.signs box24044_9_gram3_run0 0 0 3 11 (-128130309037163) false = box24044_9_gram3_left := by decide +kernel

private def box24044_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram3_run0 0 0 3 11 (-128130309037163) true).map Grid.toRows)
private def box24044_9_gram3_right : Option (Grid 12) := box24044_9_gram3_rightRows.map Grid.ofRows
private theorem box24044_9_gram3_right_eq : splitChild? row24044Orientation.signs box24044_9_gram3_run0 0 0 3 11 (-128130309037163) true = box24044_9_gram3_right := by decide +kernel

private def box24044_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram3_left.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_9_gram4_run0 : Option (Grid 12) := box24044_9_gram4_run0Rows.map Grid.ofRows
private theorem box24044_9_gram4_run0_eq : (box24044_9_gram3_left.bind (run row24044Orientation.signs 1 0xb031)) = box24044_9_gram4_run0 := by decide +kernel

private theorem box24044_9_gram4_run : box24044_9_gram3_left.bind (run row24044Orientation.signs 1 0xb031) = box24044_9_gram4_run0 :=
  box24044_9_gram4_run0_eq

def box24044_9_gram4 : Tree 12 := .close 1 0xb031
private theorem box24044_9_gram4_checked : box24044_9_gram4.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box24044_9_gram4_run (by decide +kernel)

private def box24044_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram3_right.bind (run row24044Orientation.signs 20 0x8493425321533240738585b14051432150212130908342532153324098b381b380b3b083425353b1))).map Grid.toRows)
private def box24044_9_gram5_run0 : Option (Grid 12) := box24044_9_gram5_run0Rows.map Grid.ofRows
private theorem box24044_9_gram5_run0_eq : (box24044_9_gram3_right.bind (run row24044Orientation.signs 20 0x8493425321533240738585b14051432150212130908342532153324098b381b380b3b083425353b1)) = box24044_9_gram5_run0 := by decide +kernel

private theorem box24044_9_gram5_run : box24044_9_gram3_right.bind (run row24044Orientation.signs 20 0x8493425321533240738585b14051432150212130908342532153324098b381b380b3b083425353b1) = box24044_9_gram5_run0 :=
  box24044_9_gram5_run0_eq

private def box24044_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram5_run0 0 0 3 11 (-124130317596025) false).map Grid.toRows)
private def box24044_9_gram5_left : Option (Grid 12) := box24044_9_gram5_leftRows.map Grid.ofRows
private theorem box24044_9_gram5_left_eq : splitChild? row24044Orientation.signs box24044_9_gram5_run0 0 0 3 11 (-124130317596025) false = box24044_9_gram5_left := by decide +kernel

private def box24044_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram5_run0 0 0 3 11 (-124130317596025) true).map Grid.toRows)
private def box24044_9_gram5_right : Option (Grid 12) := box24044_9_gram5_rightRows.map Grid.ofRows
private theorem box24044_9_gram5_right_eq : splitChild? row24044Orientation.signs box24044_9_gram5_run0 0 0 3 11 (-124130317596025) true = box24044_9_gram5_right := by decide +kernel

private def box24044_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram5_left.bind (run row24044Orientation.signs 32 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532743295b185b184b1b25164b063b0b6906490324021307420738598b385b391b381b3b083b253425321537532703253b143b140b1b2514051b031502132402130))).map Grid.toRows)
private def box24044_9_gram6_run0 : Option (Grid 12) := box24044_9_gram6_run0Rows.map Grid.ofRows
private theorem box24044_9_gram6_run0_eq : (box24044_9_gram5_left.bind (run row24044Orientation.signs 32 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532743295b185b184b1b25164b063b0b6906490324021307420738598b385b391b381b3b083b253425321537532703253b143b140b1b2514051b031502132402130)) = box24044_9_gram6_run0 := by decide +kernel

private def box24044_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram6_run0.bind (run row24044Orientation.signs 14 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532))).map Grid.toRows)
private def box24044_9_gram6_run32 : Option (Grid 12) := box24044_9_gram6_run32Rows.map Grid.ofRows
private theorem box24044_9_gram6_run32_eq : (box24044_9_gram6_run0.bind (run row24044Orientation.signs 14 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532)) = box24044_9_gram6_run32 := by decide +kernel

private theorem box24044_9_gram6_run : box24044_9_gram5_left.bind (run row24044Orientation.signs 46 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532743295b185b184b1b25164b063b0b6906490324021307420738598b385b391b381b3b083b253425321537532703253b143b140b1b2514051b031502132402130) = box24044_9_gram6_run32 :=
  run_from_eq row24044Orientation.signs 32 14 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532743295b185b184b1b25164b063b0b6906490324021307420738598b385b391b381b3b083b253425321537532703253b143b140b1b2514051b031502132402130 box24044_9_gram6_run0_eq (box24044_9_gram6_run32_eq)

def box24044_9_gram6 : Tree 12 := .close 46 0x72a6a296a985a875a86586a476a4869395839283825365b263b27532743295b185b184b1b25164b063b0b6906490324021307420738598b385b391b381b3b083b253425321537532703253b143b140b1b2514051b031502132402130
private theorem box24044_9_gram6_checked : box24044_9_gram6.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box24044_9_gram6_run (by decide +kernel)

private def box24044_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram5_right.bind (run row24044Orientation.signs 32 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a44253743270324321324021307420425321537032432132402130425321534321649032402130a2b594b1b2514051324021307385ba848493918390834253215385b194b184b150b198b391b381b3b08353b140514321502132402130))).map Grid.toRows)
private def box24044_9_gram7_run0 : Option (Grid 12) := box24044_9_gram7_run0Rows.map Grid.ofRows
private theorem box24044_9_gram7_run0_eq : (box24044_9_gram5_right.bind (run row24044Orientation.signs 32 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a44253743270324321324021307420425321537032432132402130425321534321649032402130a2b594b1b2514051324021307385ba848493918390834253215385b194b184b150b198b391b381b3b08353b140514321502132402130)) = box24044_9_gram7_run0 := by decide +kernel

private def box24044_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram7_run0.bind (run row24044Orientation.signs 32 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a442537432703243213240213074204253215370324321324021304253))).map Grid.toRows)
private def box24044_9_gram7_run32 : Option (Grid 12) := box24044_9_gram7_run32Rows.map Grid.ofRows
private theorem box24044_9_gram7_run32_eq : (box24044_9_gram7_run0.bind (run row24044Orientation.signs 32 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a442537432703243213240213074204253215370324321324021304253)) = box24044_9_gram7_run32 := by decide +kernel

private def box24044_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram7_run32.bind (run row24044Orientation.signs 32 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4))).map Grid.toRows)
private def box24044_9_gram7_run64 : Option (Grid 12) := box24044_9_gram7_run64Rows.map Grid.ofRows
private theorem box24044_9_gram7_run64_eq : (box24044_9_gram7_run32.bind (run row24044Orientation.signs 32 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4)) = box24044_9_gram7_run64 := by decide +kernel

private def box24044_9_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram7_run64.bind (run row24044Orientation.signs 7 0x76a482b342532153a24360727642))).map Grid.toRows)
private def box24044_9_gram7_run96 : Option (Grid 12) := box24044_9_gram7_run96Rows.map Grid.ofRows
private theorem box24044_9_gram7_run96_eq : (box24044_9_gram7_run64.bind (run row24044Orientation.signs 7 0x76a482b342532153a24360727642)) = box24044_9_gram7_run96 := by decide +kernel

private theorem box24044_9_gram7_run : box24044_9_gram5_right.bind (run row24044Orientation.signs 103 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a44253743270324321324021307420425321537032432132402130425321534321649032402130a2b594b1b2514051324021307385ba848493918390834253215385b194b184b150b198b391b381b3b08353b140514321502132402130) = box24044_9_gram7_run96 :=
  run_from_eq row24044Orientation.signs 32 71 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a44253743270324321324021307420425321537032432132402130425321534321649032402130a2b594b1b2514051324021307385ba848493918390834253215385b194b184b150b198b391b381b3b08353b140514321502132402130 box24044_9_gram7_run0_eq (run_from_eq row24044Orientation.signs 32 39 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a442537432703243213240213074204253215370324321324021304253 box24044_9_gram7_run32_eq (run_from_eq row24044Orientation.signs 32 7 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4 box24044_9_gram7_run64_eq (box24044_9_gram7_run96_eq)))

private def box24044_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram7_run96 0 0 3 11 (-122130321875456) false).map Grid.toRows)
private def box24044_9_gram7_left : Option (Grid 12) := box24044_9_gram7_leftRows.map Grid.ofRows
private theorem box24044_9_gram7_left_eq : splitChild? row24044Orientation.signs box24044_9_gram7_run96 0 0 3 11 (-122130321875456) false = box24044_9_gram7_left := by decide +kernel

private def box24044_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram7_run96 0 0 3 11 (-122130321875456) true).map Grid.toRows)
private def box24044_9_gram7_right : Option (Grid 12) := box24044_9_gram7_rightRows.map Grid.ofRows
private theorem box24044_9_gram7_right_eq : splitChild? row24044Orientation.signs box24044_9_gram7_run96 0 0 3 11 (-122130321875456) true = box24044_9_gram7_right := by decide +kernel

private def box24044_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram7_left.bind (run row24044Orientation.signs 32 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240742021b5a3857385a87576a498b394b382b391b381b380b39283b083b25382534253a243a3726072764275327432703253b143b150b1b251b031649032407420))).map Grid.toRows)
private def box24044_9_gram8_run0 : Option (Grid 12) := box24044_9_gram8_run0Rows.map Grid.ofRows
private theorem box24044_9_gram8_run0_eq : (box24044_9_gram7_left.bind (run row24044Orientation.signs 32 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240742021b5a3857385a87576a498b394b382b391b381b380b39283b083b25382534253a243a3726072764275327432703253b143b150b1b251b031649032407420)) = box24044_9_gram8_run0 := by decide +kernel

private def box24044_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram8_run0.bind (run row24044Orientation.signs 32 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240))).map Grid.toRows)
private def box24044_9_gram8_run32 : Option (Grid 12) := box24044_9_gram8_run32Rows.map Grid.ofRows
private theorem box24044_9_gram8_run32_eq : (box24044_9_gram8_run0.bind (run row24044Orientation.signs 32 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240)) = box24044_9_gram8_run32 := by decide +kernel

private def box24044_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram8_run32.bind (run row24044Orientation.signs 21 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390))).map Grid.toRows)
private def box24044_9_gram8_run64 : Option (Grid 12) := box24044_9_gram8_run64Rows.map Grid.ofRows
private theorem box24044_9_gram8_run64_eq : (box24044_9_gram8_run32.bind (run row24044Orientation.signs 21 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390)) = box24044_9_gram8_run64 := by decide +kernel

private theorem box24044_9_gram8_run : box24044_9_gram7_left.bind (run row24044Orientation.signs 85 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240742021b5a3857385a87576a498b394b382b391b381b380b39283b083b25382534253a243a3726072764275327432703253b143b150b1b251b031649032407420) = box24044_9_gram8_run64 :=
  run_from_eq row24044Orientation.signs 32 53 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240742021b5a3857385a87576a498b394b382b391b381b380b39283b083b25382534253a243a3726072764275327432703253b143b150b1b251b031649032407420 box24044_9_gram8_run0_eq (run_from_eq row24044Orientation.signs 32 21 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240 box24044_9_gram8_run32_eq (box24044_9_gram8_run64_eq))

def box24044_9_gram8 : Tree 12 := .close 85 0x908686a460a4a094a96464a3a8938693a043a3726372a0726072a9627642a34294b14051432164906390324021307420a296a9857385a87576a47094849395839283918390834253a243a3726072976276427532743295b185b194b184b150b140514321502164903240742021b5a3857385a87576a498b394b382b391b381b380b39283b083b25382534253a243a3726072764275327432703253b143b150b1b251b031649032407420
private theorem box24044_9_gram8_checked : box24044_9_gram8.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box24044_9_gram8_run (by decide +kernel)

private def box24044_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram7_right.bind (run row24044Orientation.signs 32 0x9076978576858675976576a47094958390836072976276427532743295b185b165b153b1869194b064b091b061b0b69064906190924032407420531081b390b380b350b140b1b031))).map Grid.toRows)
private def box24044_9_gram9_run0 : Option (Grid 12) := box24044_9_gram9_run0Rows.map Grid.ofRows
private theorem box24044_9_gram9_run0_eq : (box24044_9_gram7_right.bind (run row24044Orientation.signs 32 0x9076978576858675976576a47094958390836072976276427532743295b185b165b153b1869194b064b091b061b0b69064906190924032407420531081b390b380b350b140b1b031)) = box24044_9_gram9_run0 := by decide +kernel

private def box24044_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram9_run0.bind (run row24044Orientation.signs 4 0x9076978576858675))).map Grid.toRows)
private def box24044_9_gram9_run32 : Option (Grid 12) := box24044_9_gram9_run32Rows.map Grid.ofRows
private theorem box24044_9_gram9_run32_eq : (box24044_9_gram9_run0.bind (run row24044Orientation.signs 4 0x9076978576858675)) = box24044_9_gram9_run32 := by decide +kernel

private theorem box24044_9_gram9_run : box24044_9_gram7_right.bind (run row24044Orientation.signs 36 0x9076978576858675976576a47094958390836072976276427532743295b185b165b153b1869194b064b091b061b0b69064906190924032407420531081b390b380b350b140b1b031) = box24044_9_gram9_run32 :=
  run_from_eq row24044Orientation.signs 32 4 0x9076978576858675976576a47094958390836072976276427532743295b185b165b153b1869194b064b091b061b0b69064906190924032407420531081b390b380b350b140b1b031 box24044_9_gram9_run0_eq (box24044_9_gram9_run32_eq)

def box24044_9_gram9 : Tree 12 := .close 36 0x9076978576858675976576a47094958390836072976276427532743295b185b165b153b1869194b064b091b061b0b69064906190924032407420531081b390b380b350b140b1b031
private theorem box24044_9_gram9_checked : box24044_9_gram9.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box24044_9_gram9_run (by decide +kernel)

def box24044_9_gram7 : Tree 12 := .split 103 0x76a482b342532153a2436072764274327032b251432164902130742076a4a372607276426490324076a4425360727642432164902130742076a442532153607276427432703264903240742076a4425360727642743270324321649032402130742076a442532153607276423240742076a44253743270324321324021307420425321537032432132402130425321534321649032402130a2b594b1b2514051324021307385ba848493918390834253215385b194b184b150b198b391b381b3b08353b140514321502132402130 3 11 (-122130321875456) box24044_9_gram8 box24044_9_gram9
private theorem box24044_9_gram7_checked : box24044_9_gram7.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box24044_9_gram7_run box24044_9_gram7_left_eq box24044_9_gram7_right_eq box24044_9_gram8_checked box24044_9_gram9_checked

def box24044_9_gram5 : Tree 12 := .split 20 0x8493425321533240738585b14051432150212130908342532153324098b381b380b3b083425353b1 3 11 (-124130317596025) box24044_9_gram6 box24044_9_gram7
private theorem box24044_9_gram5_checked : box24044_9_gram5.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box24044_9_gram5_run box24044_9_gram5_left_eq box24044_9_gram5_right_eq box24044_9_gram6_checked box24044_9_gram7_checked

def box24044_9_gram3 : Tree 12 := .split 4 0x9543432121303240 3 11 (-128130309037163) box24044_9_gram4 box24044_9_gram5
private theorem box24044_9_gram3_checked : box24044_9_gram3.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box24044_9_gram3_run box24044_9_gram3_left_eq box24044_9_gram3_right_eq box24044_9_gram4_checked box24044_9_gram5_checked

def box24044_9_gram1 : Tree 12 := .split 3 0x53b1b0314321 3 11 (-136130291919438) box24044_9_gram2 box24044_9_gram3
private theorem box24044_9_gram1_checked : box24044_9_gram1.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box24044_9_gram1_run box24044_9_gram1_left_eq box24044_9_gram1_right_eq box24044_9_gram2_checked box24044_9_gram3_checked

private def box24044_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram0_right.bind (run row24044Orientation.signs 20 0x32402140425340514321502121303240b3544253b051405143215021213032404321213032404321))).map Grid.toRows)
private def box24044_9_gram10_run0 : Option (Grid 12) := box24044_9_gram10_run0Rows.map Grid.ofRows
private theorem box24044_9_gram10_run0_eq : (box24044_9_gram0_right.bind (run row24044Orientation.signs 20 0x32402140425340514321502121303240b3544253b051405143215021213032404321213032404321)) = box24044_9_gram10_run0 := by decide +kernel

private theorem box24044_9_gram10_run : box24044_9_gram0_right.bind (run row24044Orientation.signs 20 0x32402140425340514321502121303240b3544253b051405143215021213032404321213032404321) = box24044_9_gram10_run0 :=
  box24044_9_gram10_run0_eq

private def box24044_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram10_run0 0 0 3 11 (-103751871613141) false).map Grid.toRows)
private def box24044_9_gram10_left : Option (Grid 12) := box24044_9_gram10_leftRows.map Grid.ofRows
private theorem box24044_9_gram10_left_eq : splitChild? row24044Orientation.signs box24044_9_gram10_run0 0 0 3 11 (-103751871613141) false = box24044_9_gram10_left := by decide +kernel

private def box24044_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram10_run0 0 0 3 11 (-103751871613141) true).map Grid.toRows)
private def box24044_9_gram10_right : Option (Grid 12) := box24044_9_gram10_rightRows.map Grid.ofRows
private theorem box24044_9_gram10_right_eq : splitChild? row24044Orientation.signs box24044_9_gram10_run0 0 0 3 11 (-103751871613141) true = box24044_9_gram10_right := by decide +kernel

private def box24044_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram10_left.bind (run row24044Orientation.signs 5 0xb08380b1b05150212130))).map Grid.toRows)
private def box24044_9_gram11_run0 : Option (Grid 12) := box24044_9_gram11_run0Rows.map Grid.ofRows
private theorem box24044_9_gram11_run0_eq : (box24044_9_gram10_left.bind (run row24044Orientation.signs 5 0xb08380b1b05150212130)) = box24044_9_gram11_run0 := by decide +kernel

private theorem box24044_9_gram11_run : box24044_9_gram10_left.bind (run row24044Orientation.signs 5 0xb08380b1b05150212130) = box24044_9_gram11_run0 :=
  box24044_9_gram11_run0_eq

private def box24044_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram11_run0 0 0 3 11 (-111941098884014) false).map Grid.toRows)
private def box24044_9_gram11_left : Option (Grid 12) := box24044_9_gram11_leftRows.map Grid.ofRows
private theorem box24044_9_gram11_left_eq : splitChild? row24044Orientation.signs box24044_9_gram11_run0 0 0 3 11 (-111941098884014) false = box24044_9_gram11_left := by decide +kernel

private def box24044_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row24044Orientation.signs box24044_9_gram11_run0 0 0 3 11 (-111941098884014) true).map Grid.toRows)
private def box24044_9_gram11_right : Option (Grid 12) := box24044_9_gram11_rightRows.map Grid.ofRows
private theorem box24044_9_gram11_right_eq : splitChild? row24044Orientation.signs box24044_9_gram11_run0 0 0 3 11 (-111941098884014) true = box24044_9_gram11_right := by decide +kernel

private def box24044_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram11_left.bind (run row24044Orientation.signs 32 0x9587978585b497a48493954397627642753295b194b06490a9607420a0877385a875a09494b391b3908342537532703284b153b143b14051a960a940324084305310431091b8a087a05498b381b390b380b350b140b1b031))).map Grid.toRows)
private def box24044_9_gram12_run0 : Option (Grid 12) := box24044_9_gram12_run0Rows.map Grid.ofRows
private theorem box24044_9_gram12_run0_eq : (box24044_9_gram11_left.bind (run row24044Orientation.signs 32 0x9587978585b497a48493954397627642753295b194b06490a9607420a0877385a875a09494b391b3908342537532703284b153b143b14051a960a940324084305310431091b8a087a05498b381b390b380b350b140b1b031)) = box24044_9_gram12_run0 := by decide +kernel

private def box24044_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram12_run0.bind (run row24044Orientation.signs 12 0x9587978585b497a48493954397627642753295b194b06490))).map Grid.toRows)
private def box24044_9_gram12_run32 : Option (Grid 12) := box24044_9_gram12_run32Rows.map Grid.ofRows
private theorem box24044_9_gram12_run32_eq : (box24044_9_gram12_run0.bind (run row24044Orientation.signs 12 0x9587978585b497a48493954397627642753295b194b06490)) = box24044_9_gram12_run32 := by decide +kernel

private theorem box24044_9_gram12_run : box24044_9_gram11_left.bind (run row24044Orientation.signs 44 0x9587978585b497a48493954397627642753295b194b06490a9607420a0877385a875a09494b391b3908342537532703284b153b143b14051a960a940324084305310431091b8a087a05498b381b390b380b350b140b1b031) = box24044_9_gram12_run32 :=
  run_from_eq row24044Orientation.signs 32 12 0x9587978585b497a48493954397627642753295b194b06490a9607420a0877385a875a09494b391b3908342537532703284b153b143b14051a960a940324084305310431091b8a087a05498b381b390b380b350b140b1b031 box24044_9_gram12_run0_eq (box24044_9_gram12_run32_eq)

def box24044_9_gram12 : Tree 12 := .close 44 0x9587978585b497a48493954397627642753295b194b06490a9607420a0877385a875a09494b391b3908342537532703284b153b143b14051a960a940324084305310431091b8a087a05498b381b390b380b350b140b1b031
private theorem box24044_9_gram12_checked : box24044_9_gram12.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box24044_9_gram12_run (by decide +kernel)

private def box24044_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram11_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_9_gram13_run0 : Option (Grid 12) := box24044_9_gram13_run0Rows.map Grid.ofRows
private theorem box24044_9_gram13_run0_eq : (box24044_9_gram11_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_9_gram13_run0 := by decide +kernel

private theorem box24044_9_gram13_run : box24044_9_gram11_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_9_gram13_run0 :=
  box24044_9_gram13_run0_eq

def box24044_9_gram13 : Tree 12 := .close 1 0xb031
private theorem box24044_9_gram13_checked : box24044_9_gram13.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box24044_9_gram13_run (by decide +kernel)

def box24044_9_gram11 : Tree 12 := .split 5 0xb08380b1b05150212130 3 11 (-111941098884014) box24044_9_gram12 box24044_9_gram13
private theorem box24044_9_gram11_checked : box24044_9_gram11.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box24044_9_gram11_run box24044_9_gram11_left_eq box24044_9_gram11_right_eq box24044_9_gram12_checked box24044_9_gram13_checked

private def box24044_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box24044_9_gram10_right.bind (run row24044Orientation.signs 1 0xb031))).map Grid.toRows)
private def box24044_9_gram14_run0 : Option (Grid 12) := box24044_9_gram14_run0Rows.map Grid.ofRows
private theorem box24044_9_gram14_run0_eq : (box24044_9_gram10_right.bind (run row24044Orientation.signs 1 0xb031)) = box24044_9_gram14_run0 := by decide +kernel

private theorem box24044_9_gram14_run : box24044_9_gram10_right.bind (run row24044Orientation.signs 1 0xb031) = box24044_9_gram14_run0 :=
  box24044_9_gram14_run0_eq

def box24044_9_gram14 : Tree 12 := .close 1 0xb031
private theorem box24044_9_gram14_checked : box24044_9_gram14.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box24044_9_gram14_run (by decide +kernel)

def box24044_9_gram10 : Tree 12 := .split 20 0x32402140425340514321502121303240b3544253b051405143215021213032404321213032404321 3 11 (-103751871613141) box24044_9_gram11 box24044_9_gram14
private theorem box24044_9_gram10_checked : box24044_9_gram10.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box24044_9_gram10_run box24044_9_gram10_left_eq box24044_9_gram10_right_eq box24044_9_gram11_checked box24044_9_gram14_checked

def box24044_9_gram0 : Tree 12 := .split 8 0x8051502121303210a87585b1b0412140 3 11 (-120130326154887) box24044_9_gram1 box24044_9_gram10
private theorem box24044_9_gram0_checked : box24044_9_gram0.checkToFrom row24044Orientation.signs (fun _ => false) box24044_9_start = true :=
  Tree.checkToFrom_split_eq box24044_9_gram0_run box24044_9_gram0_left_eq box24044_9_gram0_right_eq box24044_9_gram1_checked box24044_9_gram10_checked

def box24044_9 : CoherenceTree 12 := .box box24044_9_gram0

theorem box24044_9_checked : box24044_9.withAngles row24044Pattern row24044Orientation.signs row24044Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row24044Pattern) (s := row24044Orientation.signs) (cuts := row24044Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box24044_9_gram0)
    box24044_9_start_eq box24044_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
