module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Box08.Bounds

/-! # Gram checks for row 22706 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22706_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram32_left.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
private def box22706_8_gram33_run0 : Option (Grid 12) := box22706_8_gram33_run0Rows.map Grid.ofRows
private theorem box22706_8_gram33_run0_eq : (box22706_8_gram32_left.bind (run row22706Orientation.signs 1 0xa154)) = box22706_8_gram33_run0 := by decide +kernel

private theorem box22706_8_gram33_run : box22706_8_gram32_left.bind (run row22706Orientation.signs 1 0xa154) = box22706_8_gram33_run0 :=
  box22706_8_gram33_run0_eq

private def box22706_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram33_run0 0 0 0 5 (164432082183782) false).map Grid.toRows)
private def box22706_8_gram33_left : Option (Grid 12) := box22706_8_gram33_leftRows.map Grid.ofRows
private theorem box22706_8_gram33_left_eq : splitChild? row22706Orientation.signs box22706_8_gram33_run0 0 0 0 5 (164432082183782) false = box22706_8_gram33_left := by decide +kernel

private def box22706_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram33_run0 0 0 0 5 (164432082183782) true).map Grid.toRows)
private def box22706_8_gram33_right : Option (Grid 12) := box22706_8_gram33_rightRows.map Grid.ofRows
private theorem box22706_8_gram33_right_eq : splitChild? row22706Orientation.signs box22706_8_gram33_run0 0 0 0 5 (164432082183782) true = box22706_8_gram33_right := by decide +kernel

private def box22706_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram33_left.bind (run row22706Orientation.signs 23 0x50315021215021305320321021535321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box22706_8_gram34_run0 : Option (Grid 12) := box22706_8_gram34_run0Rows.map Grid.ofRows
private theorem box22706_8_gram34_run0_eq : (box22706_8_gram33_left.bind (run row22706Orientation.signs 23 0x50315021215021305320321021535321502121502130532032105021215021303210502121502130321050212150)) = box22706_8_gram34_run0 := by decide +kernel

private theorem box22706_8_gram34_run : box22706_8_gram33_left.bind (run row22706Orientation.signs 23 0x50315021215021305320321021535321502121502130532032105021215021303210502121502130321050212150) = box22706_8_gram34_run0 :=
  box22706_8_gram34_run0_eq

def box22706_8_gram34 : Tree 12 := .close 23 0x50315021215021305320321021535321502121502130532032105021215021303210502121502130321050212150
private theorem box22706_8_gram34_checked : box22706_8_gram34.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram34_run (by decide +kernel)

private def box22706_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram33_right.bind (run row22706Orientation.signs 4 0xa3416490a0514051))).map Grid.toRows)
private def box22706_8_gram35_run0 : Option (Grid 12) := box22706_8_gram35_run0Rows.map Grid.ofRows
private theorem box22706_8_gram35_run0_eq : (box22706_8_gram33_right.bind (run row22706Orientation.signs 4 0xa3416490a0514051)) = box22706_8_gram35_run0 := by decide +kernel

private theorem box22706_8_gram35_run : box22706_8_gram33_right.bind (run row22706Orientation.signs 4 0xa3416490a0514051) = box22706_8_gram35_run0 :=
  box22706_8_gram35_run0_eq

private def box22706_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram35_run0 0 0 4 5 (139403343787288) false).map Grid.toRows)
private def box22706_8_gram35_left : Option (Grid 12) := box22706_8_gram35_leftRows.map Grid.ofRows
private theorem box22706_8_gram35_left_eq : splitChild? row22706Orientation.signs box22706_8_gram35_run0 0 0 4 5 (139403343787288) false = box22706_8_gram35_left := by decide +kernel

private def box22706_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram35_run0 0 0 4 5 (139403343787288) true).map Grid.toRows)
private def box22706_8_gram35_right : Option (Grid 12) := box22706_8_gram35_rightRows.map Grid.ofRows
private theorem box22706_8_gram35_right_eq : splitChild? row22706Orientation.signs box22706_8_gram35_run0 0 0 4 5 (139403343787288) true = box22706_8_gram35_right := by decide +kernel

private def box22706_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram35_left.bind (run row22706Orientation.signs 3 0xa240a1549541))).map Grid.toRows)
private def box22706_8_gram36_run0 : Option (Grid 12) := box22706_8_gram36_run0Rows.map Grid.ofRows
private theorem box22706_8_gram36_run0_eq : (box22706_8_gram35_left.bind (run row22706Orientation.signs 3 0xa240a1549541)) = box22706_8_gram36_run0 := by decide +kernel

private theorem box22706_8_gram36_run : box22706_8_gram35_left.bind (run row22706Orientation.signs 3 0xa240a1549541) = box22706_8_gram36_run0 :=
  box22706_8_gram36_run0_eq

private def box22706_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram36_run0 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22706_8_gram36_left : Option (Grid 12) := box22706_8_gram36_leftRows.map Grid.ofRows
private theorem box22706_8_gram36_left_eq : splitChild? row22706Orientation.signs box22706_8_gram36_run0 0 0 0 5 (185772444242345) false = box22706_8_gram36_left := by decide +kernel

private def box22706_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram36_run0 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22706_8_gram36_right : Option (Grid 12) := box22706_8_gram36_rightRows.map Grid.ofRows
private theorem box22706_8_gram36_right_eq : splitChild? row22706Orientation.signs box22706_8_gram36_run0 0 0 0 5 (185772444242345) true = box22706_8_gram36_right := by decide +kernel

private def box22706_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram36_left.bind (run row22706Orientation.signs 29 0xb083a253b3a2b0627532a32121303210b2a6a253a321a64021303210a3956490a9409540a2402130321060527351a05180514051215065405310))).map Grid.toRows)
private def box22706_8_gram37_run0 : Option (Grid 12) := box22706_8_gram37_run0Rows.map Grid.ofRows
private theorem box22706_8_gram37_run0_eq : (box22706_8_gram36_left.bind (run row22706Orientation.signs 29 0xb083a253b3a2b0627532a32121303210b2a6a253a321a64021303210a3956490a9409540a2402130321060527351a05180514051215065405310)) = box22706_8_gram37_run0 := by decide +kernel

private theorem box22706_8_gram37_run : box22706_8_gram36_left.bind (run row22706Orientation.signs 29 0xb083a253b3a2b0627532a32121303210b2a6a253a321a64021303210a3956490a9409540a2402130321060527351a05180514051215065405310) = box22706_8_gram37_run0 :=
  box22706_8_gram37_run0_eq

private def box22706_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram37_run0 0 0 4 5 (128118433368351) false).map Grid.toRows)
private def box22706_8_gram37_left : Option (Grid 12) := box22706_8_gram37_leftRows.map Grid.ofRows
private theorem box22706_8_gram37_left_eq : splitChild? row22706Orientation.signs box22706_8_gram37_run0 0 0 4 5 (128118433368351) false = box22706_8_gram37_left := by decide +kernel

private def box22706_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram37_run0 0 0 4 5 (128118433368351) true).map Grid.toRows)
private def box22706_8_gram37_right : Option (Grid 12) := box22706_8_gram37_rightRows.map Grid.ofRows
private theorem box22706_8_gram37_right_eq : splitChild? row22706Orientation.signs box22706_8_gram37_run0 0 0 4 5 (128118433368351) true = box22706_8_gram37_right := by decide +kernel

private def box22706_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram37_left.bind (run row22706Orientation.signs 26 0xb064b08364b0b4a06490b34060b4b064b083b3a2b4a0b264b064b083a253b3a2a051a341a321b4a0b460a154a054425343514051))).map Grid.toRows)
private def box22706_8_gram38_run0 : Option (Grid 12) := box22706_8_gram38_run0Rows.map Grid.ofRows
private theorem box22706_8_gram38_run0_eq : (box22706_8_gram37_left.bind (run row22706Orientation.signs 26 0xb064b08364b0b4a06490b34060b4b064b083b3a2b4a0b264b064b083a253b3a2a051a341a321b4a0b460a154a054425343514051)) = box22706_8_gram38_run0 := by decide +kernel

private theorem box22706_8_gram38_run : box22706_8_gram37_left.bind (run row22706Orientation.signs 26 0xb064b08364b0b4a06490b34060b4b064b083b3a2b4a0b264b064b083a253b3a2a051a341a321b4a0b460a154a054425343514051) = box22706_8_gram38_run0 :=
  box22706_8_gram38_run0_eq

def box22706_8_gram38 : Tree 12 := .close 26 0xb064b08364b0b4a06490b34060b4b064b083b3a2b4a0b264b064b083a253b3a2a051a341a321b4a0b460a154a054425343514051
private theorem box22706_8_gram38_checked : box22706_8_gram38.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram38_run (by decide +kernel)

private def box22706_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram37_right.bind (run row22706Orientation.signs 32 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064b083b3a2b1a2a321b4a0b960a6408430b1a471a470a4b264b064a754b083a253b3a2a051a321b4a0b4604250a795a395a154a054985397534253435140519540))).map Grid.toRows)
private def box22706_8_gram39_run0 : Option (Grid 12) := box22706_8_gram39_run0Rows.map Grid.ofRows
private theorem box22706_8_gram39_run0_eq : (box22706_8_gram37_right.bind (run row22706Orientation.signs 32 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064b083b3a2b1a2a321b4a0b960a6408430b1a471a470a4b264b064a754b083a253b3a2a051a321b4a0b4604250a795a395a154a054985397534253435140519540)) = box22706_8_gram39_run0 := by decide +kernel

private def box22706_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram39_run0.bind (run row22706Orientation.signs 16 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064))).map Grid.toRows)
private def box22706_8_gram39_run32 : Option (Grid 12) := box22706_8_gram39_run32Rows.map Grid.ofRows
private theorem box22706_8_gram39_run32_eq : (box22706_8_gram39_run0.bind (run row22706Orientation.signs 16 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064)) = box22706_8_gram39_run32 := by decide +kernel

private theorem box22706_8_gram39_run : box22706_8_gram37_right.bind (run row22706Orientation.signs 48 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064b083b3a2b1a2a321b4a0b960a6408430b1a471a470a4b264b064a754b083a253b3a2a051a321b4a0b4604250a795a395a154a054985397534253435140519540) = box22706_8_gram39_run32 :=
  run_from_eq row22706Orientation.signs 32 16 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064b083b3a2b1a2a321b4a0b960a6408430b1a471a470a4b264b064a754b083a253b3a2a051a321b4a0b4604250a795a395a154a054985397534253435140519540 box22706_8_gram39_run0_eq (box22706_8_gram39_run32_eq)

def box22706_8_gram39 : Tree 12 := .close 48 0x9064607276b1b78164b061b0b4a0b1a064906140b13090b8a0b680b460b4b064b083b3a2b1a2a321b4a0b960a6408430b1a471a470a4b264b064a754b083a253b3a2a051a321b4a0b4604250a795a395a154a054985397534253435140519540
private theorem box22706_8_gram39_checked : box22706_8_gram39.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram39_run (by decide +kernel)

def box22706_8_gram37 : Tree 12 := .split 29 0xb083a253b3a2b0627532a32121303210b2a6a253a321a64021303210a3956490a9409540a2402130321060527351a05180514051215065405310 4 5 (128118433368351) box22706_8_gram38 box22706_8_gram39
private theorem box22706_8_gram37_checked : box22706_8_gram37.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram37_run box22706_8_gram37_left_eq box22706_8_gram37_right_eq box22706_8_gram38_checked box22706_8_gram39_checked

private def box22706_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram36_right.bind (run row22706Orientation.signs 3 0x914343515310))).map Grid.toRows)
private def box22706_8_gram40_run0 : Option (Grid 12) := box22706_8_gram40_run0Rows.map Grid.ofRows
private theorem box22706_8_gram40_run0_eq : (box22706_8_gram36_right.bind (run row22706Orientation.signs 3 0x914343515310)) = box22706_8_gram40_run0 := by decide +kernel

private theorem box22706_8_gram40_run : box22706_8_gram36_right.bind (run row22706Orientation.signs 3 0x914343515310) = box22706_8_gram40_run0 :=
  box22706_8_gram40_run0_eq

private def box22706_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram40_run0 0 0 4 5 (128118433368351) false).map Grid.toRows)
private def box22706_8_gram40_left : Option (Grid 12) := box22706_8_gram40_leftRows.map Grid.ofRows
private theorem box22706_8_gram40_left_eq : splitChild? row22706Orientation.signs box22706_8_gram40_run0 0 0 4 5 (128118433368351) false = box22706_8_gram40_left := by decide +kernel

private def box22706_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram40_run0 0 0 4 5 (128118433368351) true).map Grid.toRows)
private def box22706_8_gram40_right : Option (Grid 12) := box22706_8_gram40_rightRows.map Grid.ofRows
private theorem box22706_8_gram40_right_eq : splitChild? row22706Orientation.signs box22706_8_gram40_run0 0 0 4 5 (128118433368351) true = box22706_8_gram40_right := by decide +kernel

private def box22706_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram40_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051))).map Grid.toRows)
private def box22706_8_gram41_run0 : Option (Grid 12) := box22706_8_gram41_run0Rows.map Grid.ofRows
private theorem box22706_8_gram41_run0_eq : (box22706_8_gram40_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051)) = box22706_8_gram41_run0 := by decide +kernel

private theorem box22706_8_gram41_run : box22706_8_gram40_left.bind (run row22706Orientation.signs 8 0xb2a6a640a253a351a051a354a1544051) = box22706_8_gram41_run0 :=
  box22706_8_gram41_run0_eq

private def box22706_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram41_run0 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22706_8_gram41_left : Option (Grid 12) := box22706_8_gram41_leftRows.map Grid.ofRows
private theorem box22706_8_gram41_left_eq : splitChild? row22706Orientation.signs box22706_8_gram41_run0 0 0 0 5 (196442625271626) false = box22706_8_gram41_left := by decide +kernel

private def box22706_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram41_run0 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22706_8_gram41_right : Option (Grid 12) := box22706_8_gram41_rightRows.map Grid.ofRows
private theorem box22706_8_gram41_right_eq : splitChild? row22706Orientation.signs box22706_8_gram41_run0 0 0 0 5 (196442625271626) true = box22706_8_gram41_right := by decide +kernel

private def box22706_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram41_left.bind (run row22706Orientation.signs 32 0x312032b8b396b2968271b9a0b960634071a4b064a754b083b3a2753280328271b4a092a06490a9403210b2a671a4a754b083a753a253b043b3a260527532a35173514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_8_gram42_run0 : Option (Grid 12) := box22706_8_gram42_run0Rows.map Grid.ofRows
private theorem box22706_8_gram42_run0_eq : (box22706_8_gram41_left.bind (run row22706Orientation.signs 32 0x312032b8b396b2968271b9a0b960634071a4b064a754b083b3a2753280328271b4a092a06490a9403210b2a671a4a754b083a753a253b043b3a260527532a35173514351a051805140513250215065405310)) = box22706_8_gram42_run0 := by decide +kernel

private def box22706_8_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram42_run0.bind (run row22706Orientation.signs 9 0x312032b8b396b2968271b9a0b960634071a4))).map Grid.toRows)
private def box22706_8_gram42_run32 : Option (Grid 12) := box22706_8_gram42_run32Rows.map Grid.ofRows
private theorem box22706_8_gram42_run32_eq : (box22706_8_gram42_run0.bind (run row22706Orientation.signs 9 0x312032b8b396b2968271b9a0b960634071a4)) = box22706_8_gram42_run32 := by decide +kernel

private theorem box22706_8_gram42_run : box22706_8_gram41_left.bind (run row22706Orientation.signs 41 0x312032b8b396b2968271b9a0b960634071a4b064a754b083b3a2753280328271b4a092a06490a9403210b2a671a4a754b083a753a253b043b3a260527532a35173514351a051805140513250215065405310) = box22706_8_gram42_run32 :=
  run_from_eq row22706Orientation.signs 32 9 0x312032b8b396b2968271b9a0b960634071a4b064a754b083b3a2753280328271b4a092a06490a9403210b2a671a4a754b083a753a253b043b3a260527532a35173514351a051805140513250215065405310 box22706_8_gram42_run0_eq (box22706_8_gram42_run32_eq)

def box22706_8_gram42 : Tree 12 := .close 41 0x312032b8b396b2968271b9a0b960634071a4b064a754b083b3a2753280328271b4a092a06490a9403210b2a671a4a754b083a753a253b043b3a260527532a35173514351a051805140513250215065405310
private theorem box22706_8_gram42_checked : box22706_8_gram42.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram42_run (by decide +kernel)

private def box22706_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram41_right.bind (run row22706Orientation.signs 32 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b08380328271b4a0a9408430321071a4a754b08342532153b043b3a2a732753280323210b2a6b4a5b583a25321539043b3a28271a3514351a0514051325021505310))).map Grid.toRows)
private def box22706_8_gram43_run0 : Option (Grid 12) := box22706_8_gram43_run0Rows.map Grid.ofRows
private theorem box22706_8_gram43_run0_eq : (box22706_8_gram41_right.bind (run row22706Orientation.signs 32 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b08380328271b4a0a9408430321071a4a754b08342532153b043b3a2a732753280323210b2a6b4a5b583a25321539043b3a28271a3514351a0514051325021505310)) = box22706_8_gram43_run0 := by decide +kernel

private def box22706_8_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram43_run0.bind (run row22706Orientation.signs 32 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b083))).map Grid.toRows)
private def box22706_8_gram43_run32 : Option (Grid 12) := box22706_8_gram43_run32Rows.map Grid.ofRows
private theorem box22706_8_gram43_run32_eq : (box22706_8_gram43_run0.bind (run row22706Orientation.signs 32 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b083)) = box22706_8_gram43_run32 := by decide +kernel

private def box22706_8_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram43_run32.bind (run row22706Orientation.signs 4 0x32b8b29682b18271))).map Grid.toRows)
private def box22706_8_gram43_run64 : Option (Grid 12) := box22706_8_gram43_run64Rows.map Grid.ofRows
private theorem box22706_8_gram43_run64_eq : (box22706_8_gram43_run32.bind (run row22706Orientation.signs 4 0x32b8b29682b18271)) = box22706_8_gram43_run64 := by decide +kernel

private theorem box22706_8_gram43_run : box22706_8_gram41_right.bind (run row22706Orientation.signs 68 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b08380328271b4a0a9408430321071a4a754b08342532153b043b3a2a732753280323210b2a6b4a5b583a25321539043b3a28271a3514351a0514051325021505310) = box22706_8_gram43_run64 :=
  run_from_eq row22706Orientation.signs 32 36 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b08380328271b4a0a9408430321071a4a754b08342532153b043b3a2a732753280323210b2a6b4a5b583a25321539043b3a28271a3514351a0514051325021505310 box22706_8_gram43_run0_eq (run_from_eq row22706Orientation.signs 32 4 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b083 box22706_8_gram43_run32_eq (box22706_8_gram43_run64_eq))

def box22706_8_gram43 : Tree 12 := .close 68 0x32b8b29682b18271b9a092a0b960b3403210b29671a4b064a754b083a2532153a3b2b3a2b1a27532b132b9a0b4a0b29680b4b064b083b3a2b1a28021b9a0b4a092a0b264b064b08380328271b4a0a9408430321071a4a754b08342532153b043b3a2a732753280323210b2a6b4a5b583a25321539043b3a28271a3514351a0514051325021505310
private theorem box22706_8_gram43_checked : box22706_8_gram43.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram43_run (by decide +kernel)

def box22706_8_gram41 : Tree 12 := .split 8 0xb2a6a640a253a351a051a354a1544051 0 5 (196442625271626) box22706_8_gram42 box22706_8_gram43
private theorem box22706_8_gram41_checked : box22706_8_gram41.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram41_run box22706_8_gram41_left_eq box22706_8_gram41_right_eq box22706_8_gram42_checked box22706_8_gram43_checked

private def box22706_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram40_right.bind (run row22706Orientation.signs 25 0xa253a940a640b4a9b2a6a395a095a253a0519541a940a6403240a395a0959754a354a154a054425391434351405195419540))).map Grid.toRows)
private def box22706_8_gram44_run0 : Option (Grid 12) := box22706_8_gram44_run0Rows.map Grid.ofRows
private theorem box22706_8_gram44_run0_eq : (box22706_8_gram40_right.bind (run row22706Orientation.signs 25 0xa253a940a640b4a9b2a6a395a095a253a0519541a940a6403240a395a0959754a354a154a054425391434351405195419540)) = box22706_8_gram44_run0 := by decide +kernel

private theorem box22706_8_gram44_run : box22706_8_gram40_right.bind (run row22706Orientation.signs 25 0xa253a940a640b4a9b2a6a395a095a253a0519541a940a6403240a395a0959754a354a154a054425391434351405195419540) = box22706_8_gram44_run0 :=
  box22706_8_gram44_run0_eq

private def box22706_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram44_run0 0 0 0 5 (196442625271626) false).map Grid.toRows)
private def box22706_8_gram44_left : Option (Grid 12) := box22706_8_gram44_leftRows.map Grid.ofRows
private theorem box22706_8_gram44_left_eq : splitChild? row22706Orientation.signs box22706_8_gram44_run0 0 0 0 5 (196442625271626) false = box22706_8_gram44_left := by decide +kernel

private def box22706_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram44_run0 0 0 0 5 (196442625271626) true).map Grid.toRows)
private def box22706_8_gram44_right : Option (Grid 12) := box22706_8_gram44_rightRows.map Grid.ofRows
private theorem box22706_8_gram44_right_eq : splitChild? row22706Orientation.signs box22706_8_gram44_run0 0 0 0 5 (196442625271626) true = box22706_8_gram44_right := by decide +kernel

private def box22706_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram44_left.bind (run row22706Orientation.signs 32 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064b0834253b3a27532b4a06490a9409540321080a9b2a6a395b08398539753a2539543b0439043b3a260527532a35173514351a051805140513250215065405310))).map Grid.toRows)
private def box22706_8_gram45_run0 : Option (Grid 12) := box22706_8_gram45_run0Rows.map Grid.ofRows
private theorem box22706_8_gram45_run0_eq : (box22706_8_gram44_left.bind (run row22706Orientation.signs 32 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064b0834253b3a27532b4a06490a9409540321080a9b2a6a395b08398539753a2539543b0439043b3a260527532a35173514351a051805140513250215065405310)) = box22706_8_gram45_run0 := by decide +kernel

private def box22706_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram45_run0.bind (run row22706Orientation.signs 32 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064))).map Grid.toRows)
private def box22706_8_gram45_run32 : Option (Grid 12) := box22706_8_gram45_run32Rows.map Grid.ofRows
private theorem box22706_8_gram45_run32_eq : (box22706_8_gram45_run0.bind (run row22706Orientation.signs 32 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064)) = box22706_8_gram45_run32 := by decide +kernel

private theorem box22706_8_gram45_run : box22706_8_gram44_left.bind (run row22706Orientation.signs 64 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064b0834253b3a27532b4a06490a9409540321080a9b2a6a395b08398539753a2539543b0439043b3a260527532a35173514351a051805140513250215065405310) = box22706_8_gram45_run32 :=
  run_from_eq row22706Orientation.signs 32 32 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064b0834253b3a27532b4a06490a9409540321080a9b2a6a395b08398539753a2539543b0439043b3a260527532a35173514351a051805140513250215065405310 box22706_8_gram45_run0_eq (box22706_8_gram45_run32_eq)

def box22706_8_gram45 : Tree 12 := .close 64 0x70627642704276b1b78142b061b0b4a0b1a0b26061506140b1306520a0b660b4b1a471a470a4b264b064a754b08364b0b4a0b460a640b34080a9a795a095b064b0834253b3a27532b4a06490a9409540321080a9b2a6a395b08398539753a2539543b0439043b3a260527532a35173514351a051805140513250215065405310
private theorem box22706_8_gram45_checked : box22706_8_gram45.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram45_run (by decide +kernel)

private def box22706_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram44_right.bind (run row22706Orientation.signs 32 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2b4a092a0321080a9b2a6b083a25342532153b043b3a26490a940a64063408430321080a9b2a6a395a0959853a253215395439043a35143514051325021505310))).map Grid.toRows)
private def box22706_8_gram46_run0 : Option (Grid 12) := box22706_8_gram46_run0Rows.map Grid.ofRows
private theorem box22706_8_gram46_run0_eq : (box22706_8_gram44_right.bind (run row22706Orientation.signs 32 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2b4a092a0321080a9b2a6b083a25342532153b043b3a26490a940a64063408430321080a9b2a6a395a0959853a253215395439043a35143514051325021505310)) = box22706_8_gram46_run0 := by decide +kernel

private def box22706_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram46_run0.bind (run row22706Orientation.signs 32 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2))).map Grid.toRows)
private def box22706_8_gram46_run32 : Option (Grid 12) := box22706_8_gram46_run32Rows.map Grid.ofRows
private theorem box22706_8_gram46_run32_eq : (box22706_8_gram46_run0.bind (run row22706Orientation.signs 32 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2)) = box22706_8_gram46_run32 := by decide +kernel

private def box22706_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram46_run32.bind (run row22706Orientation.signs 13 0x20747064427373b270b276427342604276b1b78164b042b061b0))).map Grid.toRows)
private def box22706_8_gram46_run64 : Option (Grid 12) := box22706_8_gram46_run64Rows.map Grid.ofRows
private theorem box22706_8_gram46_run64_eq : (box22706_8_gram46_run32.bind (run row22706Orientation.signs 13 0x20747064427373b270b276427342604276b1b78164b042b061b0)) = box22706_8_gram46_run64 := by decide +kernel

private theorem box22706_8_gram46_run : box22706_8_gram44_right.bind (run row22706Orientation.signs 77 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2b4a092a0321080a9b2a6b083a25342532153b043b3a26490a940a64063408430321080a9b2a6a395a0959853a253215395439043a35143514051325021505310) = box22706_8_gram46_run64 :=
  run_from_eq row22706Orientation.signs 32 45 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2b4a092a0321080a9b2a6b083a25342532153b043b3a26490a940a64063408430321080a9b2a6a395a0959853a253215395439043a35143514051325021505310 box22706_8_gram46_run0_eq (run_from_eq row22706Orientation.signs 32 13 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2 box22706_8_gram46_run32_eq (box22706_8_gram46_run64_eq))

def box22706_8_gram46 : Tree 12 := .close 77 0x20747064427373b270b276427342604276b1b78164b042b061b0b4a064903210b29660b47194b064b1936193b0839753b1a26352b9a0b4a0b340b240b29680b4b0646593b193b083b3a2b9a0b4a0b960b264b064b0832153b3a2b4a092a0321080a9b2a6b083a25342532153b043b3a26490a940a64063408430321080a9b2a6a395a0959853a253215395439043a35143514051325021505310
private theorem box22706_8_gram46_checked : box22706_8_gram46.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram46_run (by decide +kernel)

def box22706_8_gram44 : Tree 12 := .split 25 0xa253a940a640b4a9b2a6a395a095a253a0519541a940a6403240a395a0959754a354a154a054425391434351405195419540 0 5 (196442625271626) box22706_8_gram45 box22706_8_gram46
private theorem box22706_8_gram44_checked : box22706_8_gram44.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram44_run box22706_8_gram44_left_eq box22706_8_gram44_right_eq box22706_8_gram45_checked box22706_8_gram46_checked

def box22706_8_gram40 : Tree 12 := .split 3 0x914343515310 4 5 (128118433368351) box22706_8_gram41 box22706_8_gram44
private theorem box22706_8_gram40_checked : box22706_8_gram40.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram40_run box22706_8_gram40_left_eq box22706_8_gram40_right_eq box22706_8_gram41_checked box22706_8_gram44_checked

def box22706_8_gram36 : Tree 12 := .split 3 0xa240a1549541 0 5 (185772444242345) box22706_8_gram37 box22706_8_gram40
private theorem box22706_8_gram36_checked : box22706_8_gram36.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram36_run box22706_8_gram36_left_eq box22706_8_gram36_right_eq box22706_8_gram37_checked box22706_8_gram40_checked

private def box22706_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram35_right.bind (run row22706Orientation.signs 3 0xa2404375a154))).map Grid.toRows)
private def box22706_8_gram47_run0 : Option (Grid 12) := box22706_8_gram47_run0Rows.map Grid.ofRows
private theorem box22706_8_gram47_run0_eq : (box22706_8_gram35_right.bind (run row22706Orientation.signs 3 0xa2404375a154)) = box22706_8_gram47_run0 := by decide +kernel

private theorem box22706_8_gram47_run : box22706_8_gram35_right.bind (run row22706Orientation.signs 3 0xa2404375a154) = box22706_8_gram47_run0 :=
  box22706_8_gram47_run0_eq

private def box22706_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram47_run0 0 0 0 5 (185772444242345) false).map Grid.toRows)
private def box22706_8_gram47_left : Option (Grid 12) := box22706_8_gram47_leftRows.map Grid.ofRows
private theorem box22706_8_gram47_left_eq : splitChild? row22706Orientation.signs box22706_8_gram47_run0 0 0 0 5 (185772444242345) false = box22706_8_gram47_left := by decide +kernel

private def box22706_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram47_run0 0 0 0 5 (185772444242345) true).map Grid.toRows)
private def box22706_8_gram47_right : Option (Grid 12) := box22706_8_gram47_rightRows.map Grid.ofRows
private theorem box22706_8_gram47_right_eq : splitChild? row22706Orientation.signs box22706_8_gram47_run0 0 0 0 5 (185772444242345) true = box22706_8_gram47_right := by decide +kernel

private def box22706_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram47_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460b0834253b3a2b0623210b2a6a2538051a321a64021303210a095a25321303210a3959541a32164909540a24021303210a0549143605243514051215065405310))).map Grid.toRows)
private def box22706_8_gram48_run0 : Option (Grid 12) := box22706_8_gram48_run0Rows.map Grid.ofRows
private theorem box22706_8_gram48_run0_eq : (box22706_8_gram47_left.bind (run row22706Orientation.signs 32 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460b0834253b3a2b0623210b2a6a2538051a321a64021303210a095a25321303210a3959541a32164909540a24021303210a0549143605243514051215065405310)) = box22706_8_gram48_run0 := by decide +kernel

private def box22706_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram48_run0.bind (run row22706Orientation.signs 22 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460))).map Grid.toRows)
private def box22706_8_gram48_run32 : Option (Grid 12) := box22706_8_gram48_run32Rows.map Grid.ofRows
private theorem box22706_8_gram48_run32_eq : (box22706_8_gram48_run0.bind (run row22706Orientation.signs 22 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460)) = box22706_8_gram48_run32 := by decide +kernel

private theorem box22706_8_gram48_run : box22706_8_gram47_left.bind (run row22706Orientation.signs 54 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460b0834253b3a2b0623210b2a6a2538051a321a64021303210a095a25321303210a3959541a32164909540a24021303210a0549143605243514051215065405310) = box22706_8_gram48_run32 :=
  run_from_eq row22706Orientation.signs 32 22 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460b0834253b3a2b0623210b2a6a2538051a321a64021303210a095a25321303210a3959541a32164909540a24021303210a0549143605243514051215065405310 box22706_8_gram48_run0_eq (box22706_8_gram48_run32_eq)

def box22706_8_gram48 : Tree 12 := .close 54 0xb064b08364b0b4a0b310a0b6b1a4b064b193b083b4a0b960b460b940b340b064b083b3a2b042b264b4a0b460b0834253b3a2b0623210b2a6a2538051a321a64021303210a095a25321303210a3959541a32164909540a24021303210a0549143605243514051215065405310
private theorem box22706_8_gram48_checked : box22706_8_gram48.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram48_run (by decide +kernel)

private def box22706_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram47_right.bind (run row22706Orientation.signs 6 0x914364904390904343515310))).map Grid.toRows)
private def box22706_8_gram49_run0 : Option (Grid 12) := box22706_8_gram49_run0Rows.map Grid.ofRows
private theorem box22706_8_gram49_run0_eq : (box22706_8_gram47_right.bind (run row22706Orientation.signs 6 0x914364904390904343515310)) = box22706_8_gram49_run0 := by decide +kernel

private theorem box22706_8_gram49_run : box22706_8_gram47_right.bind (run row22706Orientation.signs 6 0x914364904390904343515310) = box22706_8_gram49_run0 :=
  box22706_8_gram49_run0_eq

private def box22706_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram49_run0 0 0 4 5 (150688254206224) false).map Grid.toRows)
private def box22706_8_gram49_left : Option (Grid 12) := box22706_8_gram49_leftRows.map Grid.ofRows
private theorem box22706_8_gram49_left_eq : splitChild? row22706Orientation.signs box22706_8_gram49_run0 0 0 4 5 (150688254206224) false = box22706_8_gram49_left := by decide +kernel

private def box22706_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_8_gram49_run0 0 0 4 5 (150688254206224) true).map Grid.toRows)
private def box22706_8_gram49_right : Option (Grid 12) := box22706_8_gram49_rightRows.map Grid.ofRows
private theorem box22706_8_gram49_right_eq : splitChild? row22706Orientation.signs box22706_8_gram49_run0 0 0 4 5 (150688254206224) true = box22706_8_gram49_right := by decide +kernel

private def box22706_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram49_left.bind (run row22706Orientation.signs 32 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a080a9b4a5b583b0839853b043b3a28571324080a9b2a6719470949853a25342536490a940a640a0513240a395a09597859754a354a15442539043435140519541))).map Grid.toRows)
private def box22706_8_gram50_run0 : Option (Grid 12) := box22706_8_gram50_run0Rows.map Grid.ofRows
private theorem box22706_8_gram50_run0_eq : (box22706_8_gram49_left.bind (run row22706Orientation.signs 32 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a080a9b4a5b583b0839853b043b3a28571324080a9b2a6719470949853a25342536490a940a640a0513240a395a09597859754a354a15442539043435140519541)) = box22706_8_gram50_run0 := by decide +kernel

private def box22706_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram50_run0.bind (run row22706Orientation.signs 32 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a0))).map Grid.toRows)
private def box22706_8_gram50_run32 : Option (Grid 12) := box22706_8_gram50_run32Rows.map Grid.ofRows
private theorem box22706_8_gram50_run32_eq : (box22706_8_gram50_run0.bind (run row22706Orientation.signs 32 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a0)) = box22706_8_gram50_run32 := by decide +kernel

private def box22706_8_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram50_run32.bind (run row22706Orientation.signs 24 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b0))).map Grid.toRows)
private def box22706_8_gram50_run64 : Option (Grid 12) := box22706_8_gram50_run64Rows.map Grid.ofRows
private theorem box22706_8_gram50_run64_eq : (box22706_8_gram50_run32.bind (run row22706Orientation.signs 24 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b0)) = box22706_8_gram50_run64 := by decide +kernel

private theorem box22706_8_gram50_run : box22706_8_gram49_left.bind (run row22706Orientation.signs 88 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a080a9b4a5b583b0839853b043b3a28571324080a9b2a6719470949853a25342536490a940a640a0513240a395a09597859754a354a15442539043435140519541) = box22706_8_gram50_run64 :=
  run_from_eq row22706Orientation.signs 32 56 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a080a9b4a5b583b0839853b043b3a28571324080a9b2a6719470949853a25342536490a940a640a0513240a395a09597859754a354a15442539043435140519541 box22706_8_gram50_run0_eq (run_from_eq row22706Orientation.signs 32 24 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a0 box22706_8_gram50_run32_eq (box22706_8_gram50_run64_eq))

def box22706_8_gram50 : Tree 12 := .close 88 0xb0646072b06270627642604276b1b78164b0b4a061a064904260b240a0b661b460b4b1a4b264b064b193b0836042a6b064b0b4a061a06490b960b460b940b34060b4b064b083b4a0b34080bab064b083b4a0b34080baa895b064b083b4a0b340b064b042b4a0b083b043b3a2b264b4a080a9b4a5b583b0839853b043b3a28571324080a9b2a6719470949853a25342536490a940a640a0513240a395a09597859754a354a15442539043435140519541
private theorem box22706_8_gram50_checked : box22706_8_gram50.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box22706_8_gram50_run (by decide +kernel)

private def box22706_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram49_right.bind (run row22706Orientation.signs 32 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541))).map Grid.toRows)
private def box22706_8_gram51_run0 : Option (Grid 12) := box22706_8_gram51_run0Rows.map Grid.ofRows
private theorem box22706_8_gram51_run0_eq : (box22706_8_gram49_right.bind (run row22706Orientation.signs 32 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541)) = box22706_8_gram51_run0 := by decide +kernel

private def box22706_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram51_run0.bind (run row22706Orientation.signs 32 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395))).map Grid.toRows)
private def box22706_8_gram51_run32 : Option (Grid 12) := box22706_8_gram51_run32Rows.map Grid.ofRows
private theorem box22706_8_gram51_run32_eq : (box22706_8_gram51_run0.bind (run row22706Orientation.signs 32 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395)) = box22706_8_gram51_run32 := by decide +kernel

private def box22706_8_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_8_gram51_run32.bind (run row22706Orientation.signs 29 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240))).map Grid.toRows)
private def box22706_8_gram51_run64 : Option (Grid 12) := box22706_8_gram51_run64Rows.map Grid.ofRows
private theorem box22706_8_gram51_run64_eq : (box22706_8_gram51_run32.bind (run row22706Orientation.signs 29 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240)) = box22706_8_gram51_run64 := by decide +kernel

private theorem box22706_8_gram51_run : box22706_8_gram49_right.bind (run row22706Orientation.signs 93 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541) = box22706_8_gram51_run64 :=
  run_from_eq row22706Orientation.signs 32 61 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541 box22706_8_gram51_run0_eq (run_from_eq row22706Orientation.signs 32 29 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395 box22706_8_gram51_run32_eq (box22706_8_gram51_run64_eq))

def box22706_8_gram51 : Tree 12 := .close 93 0xb064b083b342604264b0b4a064903240a0b6b296b9a5b5a4b064b583b0834253b3a26042954153418531b4a064904390b460a940a640a2409240324085a9a3b8b396b296b9a5a895a095a354b583b0839853a253425391439043b3a2604295415341853164904390a9406340a2409240324085a980a9b2a6a395a09598759754a354a25342539143904360427532a0519541534164904390a940a6403240a3957395a0959754a354a154a0544253954391439043435140519541
private theorem box22706_8_gram51_checked : box22706_8_gram51.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box22706_8_gram51_run (by decide +kernel)

def box22706_8_gram49 : Tree 12 := .split 6 0x914364904390904343515310 4 5 (150688254206224) box22706_8_gram50 box22706_8_gram51
private theorem box22706_8_gram49_checked : box22706_8_gram49.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram49_run box22706_8_gram49_left_eq box22706_8_gram49_right_eq box22706_8_gram50_checked box22706_8_gram51_checked

def box22706_8_gram47 : Tree 12 := .split 3 0xa2404375a154 0 5 (185772444242345) box22706_8_gram48 box22706_8_gram49
private theorem box22706_8_gram47_checked : box22706_8_gram47.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram47_run box22706_8_gram47_left_eq box22706_8_gram47_right_eq box22706_8_gram48_checked box22706_8_gram49_checked

def box22706_8_gram35 : Tree 12 := .split 4 0xa3416490a0514051 4 5 (139403343787288) box22706_8_gram36 box22706_8_gram47
private theorem box22706_8_gram35_checked : box22706_8_gram35.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box22706_8_gram35_run box22706_8_gram35_left_eq box22706_8_gram35_right_eq box22706_8_gram36_checked box22706_8_gram47_checked

def box22706_8_gram33 : Tree 12 := .split 1 0xa154 0 5 (164432082183782) box22706_8_gram34 box22706_8_gram35
theorem box22706_8_gram33_checked : box22706_8_gram33.checkToFrom row22706Orientation.signs (fun _ => false) box22706_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box22706_8_gram33_run box22706_8_gram33_left_eq box22706_8_gram33_right_eq box22706_8_gram34_checked box22706_8_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
