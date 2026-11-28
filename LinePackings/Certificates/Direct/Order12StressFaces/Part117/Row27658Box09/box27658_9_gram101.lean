module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram100_left.bind (run row27658Orientation.signs 8 0x42512130b39791747653327097307310))).map Grid.toRows)
private def box27658_9_gram101_run0 : Option (Grid 12) := box27658_9_gram101_run0Rows.map Grid.ofRows
private theorem box27658_9_gram101_run0_eq : (box27658_9_gram100_left.bind (run row27658Orientation.signs 8 0x42512130b39791747653327097307310)) = box27658_9_gram101_run0 := by decide +kernel

private theorem box27658_9_gram101_run : box27658_9_gram100_left.bind (run row27658Orientation.signs 8 0x42512130b39791747653327097307310) = box27658_9_gram101_run0 :=
  box27658_9_gram101_run0_eq

private def box27658_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram101_run0 0 0 1 7 (-80539250930689) false).map Grid.toRows)
private def box27658_9_gram101_left : Option (Grid 12) := box27658_9_gram101_leftRows.map Grid.ofRows
private theorem box27658_9_gram101_left_eq : splitChild? row27658Orientation.signs box27658_9_gram101_run0 0 0 1 7 (-80539250930689) false = box27658_9_gram101_left := by decide +kernel

private def box27658_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram101_run0 0 0 1 7 (-80539250930689) true).map Grid.toRows)
private def box27658_9_gram101_right : Option (Grid 12) := box27658_9_gram101_rightRows.map Grid.ofRows
private theorem box27658_9_gram101_right_eq : splitChild? row27658Orientation.signs box27658_9_gram101_run0 0 0 1 7 (-80539250930689) true = box27658_9_gram101_right := by decide +kernel

private def box27658_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram101_left.bind (run row27658Orientation.signs 17 0xb19391709740b384435050713210b0845074b0838073547180714071502121707310))).map Grid.toRows)
private def box27658_9_gram102_run0 : Option (Grid 12) := box27658_9_gram102_run0Rows.map Grid.ofRows
private theorem box27658_9_gram102_run0_eq : (box27658_9_gram101_left.bind (run row27658Orientation.signs 17 0xb19391709740b384435050713210b0845074b0838073547180714071502121707310)) = box27658_9_gram102_run0 := by decide +kernel

private theorem box27658_9_gram102_run : box27658_9_gram101_left.bind (run row27658Orientation.signs 17 0xb19391709740b384435050713210b0845074b0838073547180714071502121707310) = box27658_9_gram102_run0 :=
  box27658_9_gram102_run0_eq

private def box27658_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram102_run0 0 0 0 7 (79629762084595) false).map Grid.toRows)
private def box27658_9_gram102_left : Option (Grid 12) := box27658_9_gram102_leftRows.map Grid.ofRows
private theorem box27658_9_gram102_left_eq : splitChild? row27658Orientation.signs box27658_9_gram102_run0 0 0 0 7 (79629762084595) false = box27658_9_gram102_left := by decide +kernel

private def box27658_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram102_run0 0 0 0 7 (79629762084595) true).map Grid.toRows)
private def box27658_9_gram102_right : Option (Grid 12) := box27658_9_gram102_rightRows.map Grid.ofRows
private theorem box27658_9_gram102_right_eq : splitChild? row27658Orientation.signs box27658_9_gram102_run0 0 0 0 7 (79629762084595) true = box27658_9_gram102_right := by decide +kernel

private def box27658_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram102_left.bind (run row27658Orientation.signs 32 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b6215021847082704270b170954021307320531052103210b296b284b0849573827380739253b6436132b2814371827152715071405195415021b290927042703270217073207310))).map Grid.toRows)
private def box27658_9_gram103_run0 : Option (Grid 12) := box27658_9_gram103_run0Rows.map Grid.ofRows
private theorem box27658_9_gram103_run0_eq : (box27658_9_gram102_left.bind (run row27658Orientation.signs 32 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b6215021847082704270b170954021307320531052103210b296b284b0849573827380739253b6436132b2814371827152715071405195415021b290927042703270217073207310)) = box27658_9_gram103_run0 := by decide +kernel

private def box27658_9_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram103_run0.bind (run row27658Orientation.signs 31 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b621502184708270))).map Grid.toRows)
private def box27658_9_gram103_run32 : Option (Grid 12) := box27658_9_gram103_run32Rows.map Grid.ofRows
private theorem box27658_9_gram103_run32_eq : (box27658_9_gram103_run0.bind (run row27658Orientation.signs 31 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b621502184708270)) = box27658_9_gram103_run32 := by decide +kernel

private theorem box27658_9_gram103_run : box27658_9_gram102_left.bind (run row27658Orientation.signs 63 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b6215021847082704270b170954021307320531052103210b296b284b0849573827380739253b6436132b2814371827152715071405195415021b290927042703270217073207310) = box27658_9_gram103_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b6215021847082704270b170954021307320531052103210b296b284b0849573827380739253b6436132b2814371827152715071405195415021b290927042703270217073207310 box27658_9_gram103_run0_eq (box27658_9_gram103_run32_eq)

def box27658_9_gram103 : Tree 12 := .close 63 0x3071732032b8b397b387b796b296827392537632b621b740974095402130732053103210b296b284b184827392538132613242714051b6215021847082704270b170954021307320531052103210b296b284b0849573827380739253b6436132b2814371827152715071405195415021b290927042703270217073207310
private theorem box27658_9_gram103_checked : box27658_9_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram102_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram103_run (by decide +kernel)

private def box27658_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram102_right.bind (run row27658Orientation.signs 10 0x95403210b28182718071b2909270327021707310))).map Grid.toRows)
private def box27658_9_gram104_run0 : Option (Grid 12) := box27658_9_gram104_run0Rows.map Grid.ofRows
private theorem box27658_9_gram104_run0_eq : (box27658_9_gram102_right.bind (run row27658Orientation.signs 10 0x95403210b28182718071b2909270327021707310)) = box27658_9_gram104_run0 := by decide +kernel

private theorem box27658_9_gram104_run : box27658_9_gram102_right.bind (run row27658Orientation.signs 10 0x95403210b28182718071b2909270327021707310) = box27658_9_gram104_run0 :=
  box27658_9_gram104_run0_eq

private def box27658_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram104_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27658_9_gram104_left : Option (Grid 12) := box27658_9_gram104_leftRows.map Grid.ofRows
private theorem box27658_9_gram104_left_eq : splitChild? row27658Orientation.signs box27658_9_gram104_run0 0 0 1 7 (-86261435337567) false = box27658_9_gram104_left := by decide +kernel

private def box27658_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram104_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27658_9_gram104_right : Option (Grid 12) := box27658_9_gram104_rightRows.map Grid.ofRows
private theorem box27658_9_gram104_right_eq : splitChild? row27658Orientation.signs box27658_9_gram104_run0 0 0 1 7 (-86261435337567) true = box27658_9_gram104_right := by decide +kernel

private def box27658_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram104_left.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b6219870847098409740b5409540b296b284b184b084905361324051b69084708270b170954053103210b0848073607392536152763254715271427180715071407121707310))).map Grid.toRows)
private def box27658_9_gram105_run0 : Option (Grid 12) := box27658_9_gram105_run0Rows.map Grid.ofRows
private theorem box27658_9_gram105_run0_eq : (box27658_9_gram104_left.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b6219870847098409740b5409540b296b284b184b084905361324051b69084708270b170954053103210b0848073607392536152763254715271427180715071407121707310)) = box27658_9_gram105_run0 := by decide +kernel

private def box27658_9_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram105_run0.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b62198708470))).map Grid.toRows)
private def box27658_9_gram105_run32 : Option (Grid 12) := box27658_9_gram105_run32Rows.map Grid.ofRows
private theorem box27658_9_gram105_run32_eq : (box27658_9_gram105_run0.bind (run row27658Orientation.signs 32 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b62198708470)) = box27658_9_gram105_run32 := by decide +kernel

private def box27658_9_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram105_run32.bind (run row27658Orientation.signs 2 0xb1a2b182))).map Grid.toRows)
private def box27658_9_gram105_run64 : Option (Grid 12) := box27658_9_gram105_run64Rows.map Grid.ofRows
private theorem box27658_9_gram105_run64_eq : (box27658_9_gram105_run32.bind (run row27658Orientation.signs 2 0xb1a2b182)) = box27658_9_gram105_run64 := by decide +kernel

private theorem box27658_9_gram105_run : box27658_9_gram104_left.bind (run row27658Orientation.signs 66 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b6219870847098409740b5409540b296b284b184b084905361324051b69084708270b170954053103210b0848073607392536152763254715271427180715071407121707310) = box27658_9_gram105_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b6219870847098409740b5409540b296b284b184b084905361324051b69084708270b170954053103210b0848073607392536152763254715271427180715071407121707310 box27658_9_gram105_run0_eq (run_from_eq row27658Orientation.signs 32 2 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b62198708470 box27658_9_gram105_run32_eq (box27658_9_gram105_run64_eq))

def box27658_9_gram105 : Tree 12 := .close 66 0xb1a2b18282b1b2818271b296a2659265a16581639253b1a2956263526152862165ba86b9b296a2659265a1656152b621b52165bab296b284b18481939253b6219870847098409740b5409540b296b284b184b084905361324051b69084708270b170954053103210b0848073607392536152763254715271427180715071407121707310
private theorem box27658_9_gram105_checked : box27658_9_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram104_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram105_run (by decide +kernel)

private def box27658_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram104_right.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184925381324051b62184708270b1709170b540954053103210b296b284b184b08480739253b6436132847154714371827152714271507140715021327021707310))).map Grid.toRows)
private def box27658_9_gram106_run0 : Option (Grid 12) := box27658_9_gram106_run0Rows.map Grid.ofRows
private theorem box27658_9_gram106_run0_eq : (box27658_9_gram104_right.bind (run row27658Orientation.signs 32 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184925381324051b62184708270b1709170b540954053103210b296b284b184b08480739253b6436132847154714371827152714271507140715021327021707310)) = box27658_9_gram106_run0 := by decide +kernel

private def box27658_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram106_run0.bind (run row27658Orientation.signs 23 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184))).map Grid.toRows)
private def box27658_9_gram106_run32 : Option (Grid 12) := box27658_9_gram106_run32Rows.map Grid.ofRows
private theorem box27658_9_gram106_run32_eq : (box27658_9_gram106_run0.bind (run row27658Orientation.signs 23 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184)) = box27658_9_gram106_run32 := by decide +kernel

private theorem box27658_9_gram106_run : box27658_9_gram104_right.bind (run row27658Orientation.signs 55 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184925381324051b62184708270b1709170b540954053103210b296b284b184b08480739253b6436132847154714371827152714271507140715021327021707310) = box27658_9_gram106_run32 :=
  run_from_eq row27658Orientation.signs 32 23 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184925381324051b62184708270b1709170b540954053103210b296b284b184b08480739253b6436132847154714371827152714271507140715021327021707310 box27658_9_gram106_run0_eq (box27658_9_gram106_run32_eq)

def box27658_9_gram106 : Tree 12 := .close 55 0x21b8b296b1a59265a1658193a1b291b2b1826152b521984065bab187b296a265b721b621b52165bab296b284b184925381324051b62184708270b1709170b540954053103210b296b284b184b08480739253b6436132847154714371827152714271507140715021327021707310
private theorem box27658_9_gram106_checked : box27658_9_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram104_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram106_run (by decide +kernel)

def box27658_9_gram104 : Tree 12 := .split 10 0x95403210b28182718071b2909270327021707310 1 7 (-86261435337567) box27658_9_gram105 box27658_9_gram106
private theorem box27658_9_gram104_checked : box27658_9_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram102_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram104_run box27658_9_gram104_left_eq box27658_9_gram104_right_eq box27658_9_gram105_checked box27658_9_gram106_checked

def box27658_9_gram102 : Tree 12 := .split 17 0xb19391709740b384435050713210b0845074b0838073547180714071502121707310 0 7 (79629762084595) box27658_9_gram103 box27658_9_gram104
private theorem box27658_9_gram102_checked : box27658_9_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram101_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram102_run box27658_9_gram102_left_eq box27658_9_gram102_right_eq box27658_9_gram103_checked box27658_9_gram104_checked

private def box27658_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram101_right.bind (run row27658Orientation.signs 32 0x61976097b2966094b2849253763261328032827152714271b690917095402130321064976197b08480737632974021307320531032104051502121303210b28182715071b290b17021303210b0845074b0838073607254714071327021707310))).map Grid.toRows)
private def box27658_9_gram107_run0 : Option (Grid 12) := box27658_9_gram107_run0Rows.map Grid.ofRows
private theorem box27658_9_gram107_run0_eq : (box27658_9_gram101_right.bind (run row27658Orientation.signs 32 0x61976097b2966094b2849253763261328032827152714271b690917095402130321064976197b08480737632974021307320531032104051502121303210b28182715071b290b17021303210b0845074b0838073607254714071327021707310)) = box27658_9_gram107_run0 := by decide +kernel

private def box27658_9_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram107_run0.bind (run row27658Orientation.signs 16 0x61976097b2966094b2849253763261328032827152714271b690917095402130))).map Grid.toRows)
private def box27658_9_gram107_run32 : Option (Grid 12) := box27658_9_gram107_run32Rows.map Grid.ofRows
private theorem box27658_9_gram107_run32_eq : (box27658_9_gram107_run0.bind (run row27658Orientation.signs 16 0x61976097b2966094b2849253763261328032827152714271b690917095402130)) = box27658_9_gram107_run32 := by decide +kernel

private theorem box27658_9_gram107_run : box27658_9_gram101_right.bind (run row27658Orientation.signs 48 0x61976097b2966094b2849253763261328032827152714271b690917095402130321064976197b08480737632974021307320531032104051502121303210b28182715071b290b17021303210b0845074b0838073607254714071327021707310) = box27658_9_gram107_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x61976097b2966094b2849253763261328032827152714271b690917095402130321064976197b08480737632974021307320531032104051502121303210b28182715071b290b17021303210b0845074b0838073607254714071327021707310 box27658_9_gram107_run0_eq (box27658_9_gram107_run32_eq)

private def box27658_9_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram107_run32 0 0 0 7 (79629762084595) false).map Grid.toRows)
private def box27658_9_gram107_left : Option (Grid 12) := box27658_9_gram107_leftRows.map Grid.ofRows
private theorem box27658_9_gram107_left_eq : splitChild? row27658Orientation.signs box27658_9_gram107_run32 0 0 0 7 (79629762084595) false = box27658_9_gram107_left := by decide +kernel

private def box27658_9_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram107_run32 0 0 0 7 (79629762084595) true).map Grid.toRows)
private def box27658_9_gram107_right : Option (Grid 12) := box27658_9_gram107_rightRows.map Grid.ofRows
private theorem box27658_9_gram107_right_eq : splitChild? row27658Orientation.signs box27658_9_gram107_run32 0 0 0 7 (79629762084595) true = box27658_9_gram107_right := by decide +kernel

private def box27658_9_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram107_left.bind (run row27658Orientation.signs 19 0x21b8b296b18492839873827381738271b621987084703270b170617021709740713073207310))).map Grid.toRows)
private def box27658_9_gram108_run0 : Option (Grid 12) := box27658_9_gram108_run0Rows.map Grid.ofRows
private theorem box27658_9_gram108_run0_eq : (box27658_9_gram107_left.bind (run row27658Orientation.signs 19 0x21b8b296b18492839873827381738271b621987084703270b170617021709740713073207310)) = box27658_9_gram108_run0 := by decide +kernel

private theorem box27658_9_gram108_run : box27658_9_gram107_left.bind (run row27658Orientation.signs 19 0x21b8b296b18492839873827381738271b621987084703270b170617021709740713073207310) = box27658_9_gram108_run0 :=
  box27658_9_gram108_run0_eq

def box27658_9_gram108 : Tree 12 := .close 19 0x21b8b296b18492839873827381738271b621987084703270b170617021709740713073207310
private theorem box27658_9_gram108_checked : box27658_9_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram107_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram108_run (by decide +kernel)

private def box27658_9_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram107_right.bind (run row27658Orientation.signs 32 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130732053103210b296b184b084807392538132827152714051b62150218470b170213073203210b296b284b08482738073813261328071b6213270b17021707310))).map Grid.toRows)
private def box27658_9_gram109_run0 : Option (Grid 12) := box27658_9_gram109_run0Rows.map Grid.ofRows
private theorem box27658_9_gram109_run0_eq : (box27658_9_gram107_right.bind (run row27658Orientation.signs 32 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130732053103210b296b184b084807392538132827152714051b62150218470b170213073203210b296b284b08482738073813261328071b6213270b17021707310)) = box27658_9_gram109_run0 := by decide +kernel

private def box27658_9_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram109_run0.bind (run row27658Orientation.signs 24 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130))).map Grid.toRows)
private def box27658_9_gram109_run32 : Option (Grid 12) := box27658_9_gram109_run32Rows.map Grid.ofRows
private theorem box27658_9_gram109_run32_eq : (box27658_9_gram109_run0.bind (run row27658Orientation.signs 24 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130)) = box27658_9_gram109_run32 := by decide +kernel

private theorem box27658_9_gram109_run : box27658_9_gram107_right.bind (run row27658Orientation.signs 56 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130732053103210b296b184b084807392538132827152714051b62150218470b170213073203210b296b284b08482738073813261328071b6213270b17021707310) = box27658_9_gram109_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130732053103210b296b184b084807392538132827152714051b62150218470b170213073203210b296b284b08482738073813261328071b6213270b17021707310 box27658_9_gram109_run0_eq (box27658_9_gram109_run32_eq)

def box27658_9_gram109 : Tree 12 := .close 56 0xb84384b243b2b482b38282b1b281437182714271213032b8b397b387b187b2969253813282715271b721b74095402130732053103210b296b184b084807392538132827152714051b62150218470b170213073203210b296b284b08482738073813261328071b6213270b17021707310
private theorem box27658_9_gram109_checked : box27658_9_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram107_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram109_run (by decide +kernel)

def box27658_9_gram107 : Tree 12 := .split 48 0x61976097b2966094b2849253763261328032827152714271b690917095402130321064976197b08480737632974021307320531032104051502121303210b28182715071b290b17021303210b0845074b0838073607254714071327021707310 0 7 (79629762084595) box27658_9_gram108 box27658_9_gram109
private theorem box27658_9_gram107_checked : box27658_9_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram101_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram107_run box27658_9_gram107_left_eq box27658_9_gram107_right_eq box27658_9_gram108_checked box27658_9_gram109_checked

def box27658_9_gram101 : Tree 12 := .split 8 0x42512130b39791747653327097307310 1 7 (-80539250930689) box27658_9_gram102 box27658_9_gram107
theorem box27658_9_gram101_checked : box27658_9_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram101_run box27658_9_gram101_left_eq box27658_9_gram101_right_eq box27658_9_gram102_checked box27658_9_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
