module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13218_14_start : Option (Grid 12) := box13218_14_startRows.map Grid.ofRows
private theorem box13218_14_start_eq : (some (angleStart row13218Pattern row13218Cuts (208959985835573, 209329421742506))) = box13218_14_start := by decide +kernel

private def box13218_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_start.bind (run row13218Orientation.signs 9 0x64a36173a263a06365926032326021303210))).map Grid.toRows)
private def box13218_14_gram0_run0 : Option (Grid 12) := box13218_14_gram0_run0Rows.map Grid.ofRows
private theorem box13218_14_gram0_run0_eq : (box13218_14_start.bind (run row13218Orientation.signs 9 0x64a36173a263a06365926032326021303210)) = box13218_14_gram0_run0 := by decide +kernel

private theorem box13218_14_gram0_run : box13218_14_start.bind (run row13218Orientation.signs 9 0x64a36173a263a06365926032326021303210) = box13218_14_gram0_run0 :=
  box13218_14_gram0_run0_eq

private def box13218_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram0_run0 0 0 1 8 (121023470286590) false).map Grid.toRows)
private def box13218_14_gram0_left : Option (Grid 12) := box13218_14_gram0_leftRows.map Grid.ofRows
private theorem box13218_14_gram0_left_eq : splitChild? row13218Orientation.signs box13218_14_gram0_run0 0 0 1 8 (121023470286590) false = box13218_14_gram0_left := by decide +kernel

private def box13218_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram0_run0 0 0 1 8 (121023470286590) true).map Grid.toRows)
private def box13218_14_gram0_right : Option (Grid 12) := box13218_14_gram0_rightRows.map Grid.ofRows
private theorem box13218_14_gram0_right_eq : splitChild? row13218Orientation.signs box13218_14_gram0_run0 0 0 1 8 (121023470286590) true = box13218_14_gram0_right := by decide +kernel

private theorem box13218_14_gram1_run : box13218_14_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_14_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_14_gram0_left

private def box13218_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram0_left 0 0 1 9 (121023470286590) false).map Grid.toRows)
private def box13218_14_gram1_left : Option (Grid 12) := box13218_14_gram1_leftRows.map Grid.ofRows
private theorem box13218_14_gram1_left_eq : splitChild? row13218Orientation.signs box13218_14_gram0_left 0 0 1 9 (121023470286590) false = box13218_14_gram1_left := by decide +kernel

private def box13218_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram0_left 0 0 1 9 (121023470286590) true).map Grid.toRows)
private def box13218_14_gram1_right : Option (Grid 12) := box13218_14_gram1_rightRows.map Grid.ofRows
private theorem box13218_14_gram1_right_eq : splitChild? row13218Orientation.signs box13218_14_gram0_left 0 0 1 9 (121023470286590) true = box13218_14_gram1_right := by decide +kernel

private def box13218_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram1_left.bind (run row13218Orientation.signs 32 0x98616120619891a621a6a98681a361a36032a291a861a36160312130619891a6a98681a3a8613260619891a6a98681a361a3a981a861a3616031619881a361a3a3616198))).map Grid.toRows)
private def box13218_14_gram2_run0 : Option (Grid 12) := box13218_14_gram2_run0Rows.map Grid.ofRows
private theorem box13218_14_gram2_run0_eq : (box13218_14_gram1_left.bind (run row13218Orientation.signs 32 0x98616120619891a621a6a98681a361a36032a291a861a36160312130619891a6a98681a3a8613260619891a6a98681a361a3a981a861a3616031619881a361a3a3616198)) = box13218_14_gram2_run0 := by decide +kernel

private def box13218_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram2_run0.bind (run row13218Orientation.signs 2 0x98616120))).map Grid.toRows)
private def box13218_14_gram2_run32 : Option (Grid 12) := box13218_14_gram2_run32Rows.map Grid.ofRows
private theorem box13218_14_gram2_run32_eq : (box13218_14_gram2_run0.bind (run row13218Orientation.signs 2 0x98616120)) = box13218_14_gram2_run32 := by decide +kernel

private theorem box13218_14_gram2_run : box13218_14_gram1_left.bind (run row13218Orientation.signs 34 0x98616120619891a621a6a98681a361a36032a291a861a36160312130619891a6a98681a3a8613260619891a6a98681a361a3a981a861a3616031619881a361a3a3616198) = box13218_14_gram2_run32 :=
  run_from_eq row13218Orientation.signs 32 2 0x98616120619891a621a6a98681a361a36032a291a861a36160312130619891a6a98681a3a8613260619891a6a98681a361a3a981a861a3616031619881a361a3a3616198 box13218_14_gram2_run0_eq (box13218_14_gram2_run32_eq)

def box13218_14_gram2 : Tree 12 := .close 34 0x98616120619891a621a6a98681a361a36032a291a861a36160312130619891a6a98681a3a8613260619891a6a98681a361a3a981a861a3616031619881a361a3a3616198
private theorem box13218_14_gram2_checked : box13218_14_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram2_run (by decide +kernel)

private theorem box13218_14_gram3_run : box13218_14_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_14_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_14_gram1_right

private def box13218_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram1_right 0 0 1 8 (76870494558632) false).map Grid.toRows)
private def box13218_14_gram3_left : Option (Grid 12) := box13218_14_gram3_leftRows.map Grid.ofRows
private theorem box13218_14_gram3_left_eq : splitChild? row13218Orientation.signs box13218_14_gram1_right 0 0 1 8 (76870494558632) false = box13218_14_gram3_left := by decide +kernel

private def box13218_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram1_right 0 0 1 8 (76870494558632) true).map Grid.toRows)
private def box13218_14_gram3_right : Option (Grid 12) := box13218_14_gram3_rightRows.map Grid.ofRows
private theorem box13218_14_gram3_right_eq : splitChild? row13218Orientation.signs box13218_14_gram1_right 0 0 1 8 (76870494558632) true = box13218_14_gram3_right := by decide +kernel

private def box13218_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram3_left.bind (run row13218Orientation.signs 2 0x81a3a381))).map Grid.toRows)
private def box13218_14_gram4_run0 : Option (Grid 12) := box13218_14_gram4_run0Rows.map Grid.ofRows
private theorem box13218_14_gram4_run0_eq : (box13218_14_gram3_left.bind (run row13218Orientation.signs 2 0x81a3a381)) = box13218_14_gram4_run0 := by decide +kernel

private theorem box13218_14_gram4_run : box13218_14_gram3_left.bind (run row13218Orientation.signs 2 0x81a3a381) = box13218_14_gram4_run0 :=
  box13218_14_gram4_run0_eq

private def box13218_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram4_run0 0 0 1 9 (162270092134833) false).map Grid.toRows)
private def box13218_14_gram4_left : Option (Grid 12) := box13218_14_gram4_leftRows.map Grid.ofRows
private theorem box13218_14_gram4_left_eq : splitChild? row13218Orientation.signs box13218_14_gram4_run0 0 0 1 9 (162270092134833) false = box13218_14_gram4_left := by decide +kernel

private def box13218_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram4_run0 0 0 1 9 (162270092134833) true).map Grid.toRows)
private def box13218_14_gram4_right : Option (Grid 12) := box13218_14_gram4_rightRows.map Grid.ofRows
private theorem box13218_14_gram4_right_eq : splitChild? row13218Orientation.signs box13218_14_gram4_run0 0 0 1 9 (162270092134833) true = box13218_14_gram4_right := by decide +kernel

private def box13218_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram4_left.bind (run row13218Orientation.signs 32 0x602121602130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a8617061904187316031a23021306198a19481a361a3716376a1a981a381a0814081a86132606198a1948491a981))).map Grid.toRows)
private def box13218_14_gram5_run0 : Option (Grid 12) := box13218_14_gram5_run0Rows.map Grid.ofRows
private theorem box13218_14_gram5_run0_eq : (box13218_14_gram4_left.bind (run row13218Orientation.signs 32 0x602121602130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a8617061904187316031a23021306198a19481a361a3716376a1a981a381a0814081a86132606198a1948491a981)) = box13218_14_gram5_run0 := by decide +kernel

private def box13218_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram5_run0.bind (run row13218Orientation.signs 9 0x602121602130612032106198609821a690a6))).map Grid.toRows)
private def box13218_14_gram5_run32 : Option (Grid 12) := box13218_14_gram5_run32Rows.map Grid.ofRows
private theorem box13218_14_gram5_run32_eq : (box13218_14_gram5_run0.bind (run row13218Orientation.signs 9 0x602121602130612032106198609821a690a6)) = box13218_14_gram5_run32 := by decide +kernel

private theorem box13218_14_gram5_run : box13218_14_gram4_left.bind (run row13218Orientation.signs 41 0x602121602130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a8617061904187316031a23021306198a19481a361a3716376a1a981a381a0814081a86132606198a1948491a981) = box13218_14_gram5_run32 :=
  run_from_eq row13218Orientation.signs 32 9 0x602121602130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a8617061904187316031a23021306198a19481a361a3716376a1a981a381a0814081a86132606198a1948491a981 box13218_14_gram5_run0_eq (box13218_14_gram5_run32_eq)

def box13218_14_gram5 : Tree 12 := .close 41 0x602121602130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a8617061904187316031a23021306198a19481a361a3716376a1a981a381a0814081a86132606198a1948491a981
private theorem box13218_14_gram5_checked : box13218_14_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram5_run (by decide +kernel)

private def box13218_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram4_right.bind (run row13218Orientation.signs 32 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381408190318490326063986098a184918480738763938140819031849063989184408184904081849090814081903181a380738763a38193817081873184964031))).map Grid.toRows)
private def box13218_14_gram6_run0 : Option (Grid 12) := box13218_14_gram6_run0Rows.map Grid.ofRows
private theorem box13218_14_gram6_run0_eq : (box13218_14_gram4_right.bind (run row13218Orientation.signs 32 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381408190318490326063986098a184918480738763938140819031849063989184408184904081849090814081903181a380738763a38193817081873184964031)) = box13218_14_gram6_run0 := by decide +kernel

private def box13218_14_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram6_run0.bind (run row13218Orientation.signs 24 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381))).map Grid.toRows)
private def box13218_14_gram6_run32 : Option (Grid 12) := box13218_14_gram6_run32Rows.map Grid.ofRows
private theorem box13218_14_gram6_run32_eq : (box13218_14_gram6_run0.bind (run row13218Orientation.signs 24 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381)) = box13218_14_gram6_run32 := by decide +kernel

private theorem box13218_14_gram6_run : box13218_14_gram4_right.bind (run row13218Orientation.signs 56 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381408190318490326063986098a184918480738763938140819031849063989184408184904081849090814081903181a380738763a38193817081873184964031) = box13218_14_gram6_run32 :=
  run_from_eq row13218Orientation.signs 32 24 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381408190318490326063986098a184918480738763938140819031849063989184408184904081849090814081903181a380738763a38193817081873184964031 box13218_14_gram6_run0_eq (box13218_14_gram6_run32_eq)

private def box13218_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram6_run32 0 0 1 8 (56595996557423) false).map Grid.toRows)
private def box13218_14_gram6_left : Option (Grid 12) := box13218_14_gram6_leftRows.map Grid.ofRows
private theorem box13218_14_gram6_left_eq : splitChild? row13218Orientation.signs box13218_14_gram6_run32 0 0 1 8 (56595996557423) false = box13218_14_gram6_left := by decide +kernel

private def box13218_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram6_run32 0 0 1 8 (56595996557423) true).map Grid.toRows)
private def box13218_14_gram6_right : Option (Grid 12) := box13218_14_gram6_rightRows.map Grid.ofRows
private theorem box13218_14_gram6_right_eq : splitChild? row13218Orientation.signs box13218_14_gram6_run32 0 0 1 8 (56595996557423) true = box13218_14_gram6_right := by decide +kernel

private def box13218_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram6_left.bind (run row13218Orientation.signs 24 0x60212160213061203210609821a6a18461a36183a26390436032a3814381908140818041a83184313260a23021304310))).map Grid.toRows)
private def box13218_14_gram7_run0 : Option (Grid 12) := box13218_14_gram7_run0Rows.map Grid.ofRows
private theorem box13218_14_gram7_run0_eq : (box13218_14_gram6_left.bind (run row13218Orientation.signs 24 0x60212160213061203210609821a6a18461a36183a26390436032a3814381908140818041a83184313260a23021304310)) = box13218_14_gram7_run0 := by decide +kernel

private theorem box13218_14_gram7_run : box13218_14_gram6_left.bind (run row13218Orientation.signs 24 0x60212160213061203210609821a6a18461a36183a26390436032a3814381908140818041a83184313260a23021304310) = box13218_14_gram7_run0 :=
  box13218_14_gram7_run0_eq

def box13218_14_gram7 : Tree 12 := .close 24 0x60212160213061203210609821a6a18461a36183a26390436032a3814381908140818041a83184313260a23021304310
private theorem box13218_14_gram7_checked : box13218_14_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram7_run (by decide +kernel)

private def box13218_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram6_right.bind (run row13218Orientation.signs 32 0x32818261326121306120821032106198609821a6a18491846032904184903240a2302130431042106398619842a6918464a3a38193814381a081908140819031803184903260a2302130))).map Grid.toRows)
private def box13218_14_gram8_run0 : Option (Grid 12) := box13218_14_gram8_run0Rows.map Grid.ofRows
private theorem box13218_14_gram8_run0_eq : (box13218_14_gram6_right.bind (run row13218Orientation.signs 32 0x32818261326121306120821032106198609821a6a18491846032904184903240a2302130431042106398619842a6918464a3a38193814381a081908140819031803184903260a2302130)) = box13218_14_gram8_run0 := by decide +kernel

private def box13218_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram8_run0.bind (run row13218Orientation.signs 5 0x32818261326121306120))).map Grid.toRows)
private def box13218_14_gram8_run32 : Option (Grid 12) := box13218_14_gram8_run32Rows.map Grid.ofRows
private theorem box13218_14_gram8_run32_eq : (box13218_14_gram8_run0.bind (run row13218Orientation.signs 5 0x32818261326121306120)) = box13218_14_gram8_run32 := by decide +kernel

private theorem box13218_14_gram8_run : box13218_14_gram6_right.bind (run row13218Orientation.signs 37 0x32818261326121306120821032106198609821a6a18491846032904184903240a2302130431042106398619842a6918464a3a38193814381a081908140819031803184903260a2302130) = box13218_14_gram8_run32 :=
  run_from_eq row13218Orientation.signs 32 5 0x32818261326121306120821032106198609821a6a18491846032904184903240a2302130431042106398619842a6918464a3a38193814381a081908140819031803184903260a2302130 box13218_14_gram8_run0_eq (box13218_14_gram8_run32_eq)

def box13218_14_gram8 : Tree 12 := .close 37 0x32818261326121306120821032106198609821a6a18491846032904184903240a2302130431042106398619842a6918464a3a38193814381a081908140819031803184903260a2302130
private theorem box13218_14_gram8_checked : box13218_14_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box13218_14_gram8_run (by decide +kernel)

def box13218_14_gram6 : Tree 12 := .split 56 0x649863986098a184918481a36032a3819381a081408190318490326063986098a184918481a3807387636032a3819381408190318490326063986098a184918480738763938140819031849063989184408184904081849090814081903181a380738763a38193817081873184964031 1 8 (56595996557423) box13218_14_gram7 box13218_14_gram8
private theorem box13218_14_gram6_checked : box13218_14_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram6_run box13218_14_gram6_left_eq box13218_14_gram6_right_eq box13218_14_gram7_checked box13218_14_gram8_checked

def box13218_14_gram4 : Tree 12 := .split 2 0x81a3a381 1 9 (162270092134833) box13218_14_gram5 box13218_14_gram6
private theorem box13218_14_gram4_checked : box13218_14_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_14_gram4_run box13218_14_gram4_left_eq box13218_14_gram4_right_eq box13218_14_gram5_checked box13218_14_gram6_checked

private def box13218_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram3_right.bind (run row13218Orientation.signs 2 0x61a88031))).map Grid.toRows)
private def box13218_14_gram9_run0 : Option (Grid 12) := box13218_14_gram9_run0Rows.map Grid.ofRows
private theorem box13218_14_gram9_run0_eq : (box13218_14_gram3_right.bind (run row13218Orientation.signs 2 0x61a88031)) = box13218_14_gram9_run0 := by decide +kernel

private theorem box13218_14_gram9_run : box13218_14_gram3_right.bind (run row13218Orientation.signs 2 0x61a88031) = box13218_14_gram9_run0 :=
  box13218_14_gram9_run0_eq

private def box13218_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram9_run0 0 0 1 9 (165176446014548) false).map Grid.toRows)
private def box13218_14_gram9_left : Option (Grid 12) := box13218_14_gram9_leftRows.map Grid.ofRows
private theorem box13218_14_gram9_left_eq : splitChild? row13218Orientation.signs box13218_14_gram9_run0 0 0 1 9 (165176446014548) false = box13218_14_gram9_left := by decide +kernel

private def box13218_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram9_run0 0 0 1 9 (165176446014548) true).map Grid.toRows)
private def box13218_14_gram9_right : Option (Grid 12) := box13218_14_gram9_rightRows.map Grid.ofRows
private theorem box13218_14_gram9_right_eq : splitChild? row13218Orientation.signs box13218_14_gram9_run0 0 0 1 9 (165176446014548) true = box13218_14_gram9_right := by decide +kernel

private def box13218_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram9_left.bind (run row13218Orientation.signs 26 0xa261a23121306120321021a6603260313260a230213061a8a1946032a981a081a861a3616031326061986098a194a98190819031))).map Grid.toRows)
private def box13218_14_gram10_run0 : Option (Grid 12) := box13218_14_gram10_run0Rows.map Grid.ofRows
private theorem box13218_14_gram10_run0_eq : (box13218_14_gram9_left.bind (run row13218Orientation.signs 26 0xa261a23121306120321021a6603260313260a230213061a8a1946032a981a081a861a3616031326061986098a194a98190819031)) = box13218_14_gram10_run0 := by decide +kernel

private theorem box13218_14_gram10_run : box13218_14_gram9_left.bind (run row13218Orientation.signs 26 0xa261a23121306120321021a6603260313260a230213061a8a1946032a981a081a861a3616031326061986098a194a98190819031) = box13218_14_gram10_run0 :=
  box13218_14_gram10_run0_eq

def box13218_14_gram10 : Tree 12 := .close 26 0xa261a23121306120321021a6603260313260a230213061a8a1946032a981a081a861a3616031326061986098a194a98190819031
private theorem box13218_14_gram10_checked : box13218_14_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram10_run (by decide +kernel)

private def box13218_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram9_right.bind (run row13218Orientation.signs 7 0x6032326050626098903184919381))).map Grid.toRows)
private def box13218_14_gram11_run0 : Option (Grid 12) := box13218_14_gram11_run0Rows.map Grid.ofRows
private theorem box13218_14_gram11_run0_eq : (box13218_14_gram9_right.bind (run row13218Orientation.signs 7 0x6032326050626098903184919381)) = box13218_14_gram11_run0 := by decide +kernel

private theorem box13218_14_gram11_run : box13218_14_gram9_right.bind (run row13218Orientation.signs 7 0x6032326050626098903184919381) = box13218_14_gram11_run0 :=
  box13218_14_gram11_run0_eq

private def box13218_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram11_run0 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box13218_14_gram11_left : Option (Grid 12) := box13218_14_gram11_leftRows.map Grid.ofRows
private theorem box13218_14_gram11_left_eq : splitChild? row13218Orientation.signs box13218_14_gram11_run0 0 0 1 8 (98946982422611) false = box13218_14_gram11_left := by decide +kernel

private def box13218_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram11_run0 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box13218_14_gram11_right : Option (Grid 12) := box13218_14_gram11_rightRows.map Grid.ofRows
private theorem box13218_14_gram11_right_eq : splitChild? row13218Orientation.signs box13218_14_gram11_run0 0 0 1 8 (98946982422611) true = box13218_14_gram11_right := by decide +kernel

private def box13218_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram11_left.bind (run row13218Orientation.signs 13 0x9086a18460328490326090865062408184906098908140818031))).map Grid.toRows)
private def box13218_14_gram12_run0 : Option (Grid 12) := box13218_14_gram12_run0Rows.map Grid.ofRows
private theorem box13218_14_gram12_run0_eq : (box13218_14_gram11_left.bind (run row13218Orientation.signs 13 0x9086a18460328490326090865062408184906098908140818031)) = box13218_14_gram12_run0 := by decide +kernel

private theorem box13218_14_gram12_run : box13218_14_gram11_left.bind (run row13218Orientation.signs 13 0x9086a18460328490326090865062408184906098908140818031) = box13218_14_gram12_run0 :=
  box13218_14_gram12_run0_eq

private def box13218_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram12_run0 0 0 1 9 (187252933878527) false).map Grid.toRows)
private def box13218_14_gram12_left : Option (Grid 12) := box13218_14_gram12_leftRows.map Grid.ofRows
private theorem box13218_14_gram12_left_eq : splitChild? row13218Orientation.signs box13218_14_gram12_run0 0 0 1 9 (187252933878527) false = box13218_14_gram12_left := by decide +kernel

private def box13218_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram12_run0 0 0 1 9 (187252933878527) true).map Grid.toRows)
private def box13218_14_gram12_right : Option (Grid 12) := box13218_14_gram12_rightRows.map Grid.ofRows
private theorem box13218_14_gram12_right_eq : splitChild? row13218Orientation.signs box13218_14_gram12_run0 0 0 1 9 (187252933878527) true = box13218_14_gram12_right := by decide +kernel

private def box13218_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram12_left.bind (run row13218Orientation.signs 5 0x31606320619860989081))).map Grid.toRows)
private def box13218_14_gram13_run0 : Option (Grid 12) := box13218_14_gram13_run0Rows.map Grid.ofRows
private theorem box13218_14_gram13_run0_eq : (box13218_14_gram12_left.bind (run row13218Orientation.signs 5 0x31606320619860989081)) = box13218_14_gram13_run0 := by decide +kernel

private theorem box13218_14_gram13_run : box13218_14_gram12_left.bind (run row13218Orientation.signs 5 0x31606320619860989081) = box13218_14_gram13_run0 :=
  box13218_14_gram13_run0_eq

def box13218_14_gram13 : Tree 12 := .close 5 0x31606320619860989081
private theorem box13218_14_gram13_checked : box13218_14_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram13_run (by decide +kernel)

private def box13218_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram12_right.bind (run row13218Orientation.signs 32 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a26042508240a23021308210421032106498609842a621a69086a184a084603284905480a2603260a23021306498639861986098a0845092a3819381908190318490))).map Grid.toRows)
private def box13218_14_gram14_run0 : Option (Grid 12) := box13218_14_gram14_run0Rows.map Grid.ofRows
private theorem box13218_14_gram14_run0_eq : (box13218_14_gram12_right.bind (run row13218Orientation.signs 32 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a26042508240a23021308210421032106498609842a621a69086a184a084603284905480a2603260a23021306498639861986098a0845092a3819381908190318490)) = box13218_14_gram14_run0 := by decide +kernel

private def box13218_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram14_run0.bind (run row13218Orientation.signs 19 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a260))).map Grid.toRows)
private def box13218_14_gram14_run32 : Option (Grid 12) := box13218_14_gram14_run32Rows.map Grid.ofRows
private theorem box13218_14_gram14_run32_eq : (box13218_14_gram14_run0.bind (run row13218Orientation.signs 19 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a260)) = box13218_14_gram14_run32 := by decide +kernel

private theorem box13218_14_gram14_run : box13218_14_gram12_right.bind (run row13218Orientation.signs 51 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a26042508240a23021308210421032106498609842a621a69086a184a084603284905480a2603260a23021306498639861986098a0845092a3819381908190318490) = box13218_14_gram14_run32 :=
  run_from_eq row13218Orientation.signs 32 19 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a26042508240a23021308210421032106498609842a621a69086a184a084603284905480a2603260a23021306498639861986098a0845092a3819381908190318490 box13218_14_gram14_run0_eq (box13218_14_gram14_run32_eq)

def box13218_14_gram14 : Tree 12 := .close 51 0x4320428682618241648042602130612032106498609821a6428690866032438184906480a26042508240a23021308210421032106498609842a621a69086a184a084603284905480a2603260a23021306498639861986098a0845092a3819381908190318490
private theorem box13218_14_gram14_checked : box13218_14_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box13218_14_gram14_run (by decide +kernel)

def box13218_14_gram12 : Tree 12 := .split 13 0x9086a18460328490326090865062408184906098908140818031 1 9 (187252933878527) box13218_14_gram13 box13218_14_gram14
private theorem box13218_14_gram12_checked : box13218_14_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box13218_14_gram12_run box13218_14_gram12_left_eq box13218_14_gram12_right_eq box13218_14_gram13_checked box13218_14_gram14_checked

private def box13218_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram11_right.bind (run row13218Orientation.signs 32 0x60212160213061203210609890862163603261803240213063204210609890864263438164803260425021306498603284905490326063206198609890865092908140818031))).map Grid.toRows)
private def box13218_14_gram15_run0 : Option (Grid 12) := box13218_14_gram15_run0Rows.map Grid.ofRows
private theorem box13218_14_gram15_run0_eq : (box13218_14_gram11_right.bind (run row13218Orientation.signs 32 0x60212160213061203210609890862163603261803240213063204210609890864263438164803260425021306498603284905490326063206198609890865092908140818031)) = box13218_14_gram15_run0 := by decide +kernel

private def box13218_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram15_run0.bind (run row13218Orientation.signs 3 0x602121602130))).map Grid.toRows)
private def box13218_14_gram15_run32 : Option (Grid 12) := box13218_14_gram15_run32Rows.map Grid.ofRows
private theorem box13218_14_gram15_run32_eq : (box13218_14_gram15_run0.bind (run row13218Orientation.signs 3 0x602121602130)) = box13218_14_gram15_run32 := by decide +kernel

private theorem box13218_14_gram15_run : box13218_14_gram11_right.bind (run row13218Orientation.signs 35 0x60212160213061203210609890862163603261803240213063204210609890864263438164803260425021306498603284905490326063206198609890865092908140818031) = box13218_14_gram15_run32 :=
  run_from_eq row13218Orientation.signs 32 3 0x60212160213061203210609890862163603261803240213063204210609890864263438164803260425021306498603284905490326063206198609890865092908140818031 box13218_14_gram15_run0_eq (box13218_14_gram15_run32_eq)

def box13218_14_gram15 : Tree 12 := .close 35 0x60212160213061203210609890862163603261803240213063204210609890864263438164803260425021306498603284905490326063206198609890865092908140818031
private theorem box13218_14_gram15_checked : box13218_14_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box13218_14_gram15_run (by decide +kernel)

def box13218_14_gram11 : Tree 12 := .split 7 0x6032326050626098903184919381 1 8 (98946982422611) box13218_14_gram12 box13218_14_gram15
private theorem box13218_14_gram11_checked : box13218_14_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram11_run box13218_14_gram11_left_eq box13218_14_gram11_right_eq box13218_14_gram12_checked box13218_14_gram15_checked

def box13218_14_gram9 : Tree 12 := .split 2 0x61a88031 1 9 (165176446014548) box13218_14_gram10 box13218_14_gram11
private theorem box13218_14_gram9_checked : box13218_14_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram9_run box13218_14_gram9_left_eq box13218_14_gram9_right_eq box13218_14_gram10_checked box13218_14_gram11_checked

def box13218_14_gram3 : Tree 12 := .split 0 0x0 1 8 (76870494558632) box13218_14_gram4 box13218_14_gram9
private theorem box13218_14_gram3_checked : box13218_14_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram3_run box13218_14_gram3_left_eq box13218_14_gram3_right_eq box13218_14_gram4_checked box13218_14_gram9_checked

def box13218_14_gram1 : Tree 12 := .split 0 0x0 1 9 (121023470286590) box13218_14_gram2 box13218_14_gram3
private theorem box13218_14_gram1_checked : box13218_14_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_14_gram1_run box13218_14_gram1_left_eq box13218_14_gram1_right_eq box13218_14_gram2_checked box13218_14_gram3_checked

private theorem box13218_14_gram16_run : box13218_14_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_14_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_14_gram0_right

private def box13218_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram0_right 0 0 1 9 (121023470286590) false).map Grid.toRows)
private def box13218_14_gram16_left : Option (Grid 12) := box13218_14_gram16_leftRows.map Grid.ofRows
private theorem box13218_14_gram16_left_eq : splitChild? row13218Orientation.signs box13218_14_gram0_right 0 0 1 9 (121023470286590) false = box13218_14_gram16_left := by decide +kernel

private def box13218_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram0_right 0 0 1 9 (121023470286590) true).map Grid.toRows)
private def box13218_14_gram16_right : Option (Grid 12) := box13218_14_gram16_rightRows.map Grid.ofRows
private theorem box13218_14_gram16_right_eq : splitChild? row13218Orientation.signs box13218_14_gram0_right 0 0 1 9 (121023470286590) true = box13218_14_gram16_right := by decide +kernel

private def box13218_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram16_left.bind (run row13218Orientation.signs 9 0x918393212130321021955192519851b4b194))).map Grid.toRows)
private def box13218_14_gram17_run0 : Option (Grid 12) := box13218_14_gram17_run0Rows.map Grid.ofRows
private theorem box13218_14_gram17_run0_eq : (box13218_14_gram16_left.bind (run row13218Orientation.signs 9 0x918393212130321021955192519851b4b194)) = box13218_14_gram17_run0 := by decide +kernel

private theorem box13218_14_gram17_run : box13218_14_gram16_left.bind (run row13218Orientation.signs 9 0x918393212130321021955192519851b4b194) = box13218_14_gram17_run0 :=
  box13218_14_gram17_run0_eq

def box13218_14_gram17 : Tree 12 := .close 9 0x918393212130321021955192519851b4b194
private theorem box13218_14_gram17_checked : box13218_14_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram17_run (by decide +kernel)

private theorem box13218_14_gram18_run : box13218_14_gram16_right.bind (run row13218Orientation.signs 0 0x0) = box13218_14_gram16_right :=
  run_from_zero row13218Orientation.signs 0 box13218_14_gram16_right

private def box13218_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram16_right 0 0 1 8 (165176446014548) false).map Grid.toRows)
private def box13218_14_gram18_left : Option (Grid 12) := box13218_14_gram18_leftRows.map Grid.ofRows
private theorem box13218_14_gram18_left_eq : splitChild? row13218Orientation.signs box13218_14_gram16_right 0 0 1 8 (165176446014548) false = box13218_14_gram18_left := by decide +kernel

private def box13218_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram16_right 0 0 1 8 (165176446014548) true).map Grid.toRows)
private def box13218_14_gram18_right : Option (Grid 12) := box13218_14_gram18_rightRows.map Grid.ofRows
private theorem box13218_14_gram18_right_eq : splitChild? row13218Orientation.signs box13218_14_gram16_right 0 0 1 8 (165176446014548) true = box13218_14_gram18_right := by decide +kernel

private def box13218_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram18_left.bind (run row13218Orientation.signs 1 0x61a8))).map Grid.toRows)
private def box13218_14_gram19_run0 : Option (Grid 12) := box13218_14_gram19_run0Rows.map Grid.ofRows
private theorem box13218_14_gram19_run0_eq : (box13218_14_gram18_left.bind (run row13218Orientation.signs 1 0x61a8)) = box13218_14_gram19_run0 := by decide +kernel

private theorem box13218_14_gram19_run : box13218_14_gram18_left.bind (run row13218Orientation.signs 1 0x61a8) = box13218_14_gram19_run0 :=
  box13218_14_gram19_run0_eq

private def box13218_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram19_run0 0 0 1 9 (165176446014548) false).map Grid.toRows)
private def box13218_14_gram19_left : Option (Grid 12) := box13218_14_gram19_leftRows.map Grid.ofRows
private theorem box13218_14_gram19_left_eq : splitChild? row13218Orientation.signs box13218_14_gram19_run0 0 0 1 9 (165176446014548) false = box13218_14_gram19_left := by decide +kernel

private def box13218_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram19_run0 0 0 1 9 (165176446014548) true).map Grid.toRows)
private def box13218_14_gram19_right : Option (Grid 12) := box13218_14_gram19_rightRows.map Grid.ofRows
private theorem box13218_14_gram19_right_eq : splitChild? row13218Orientation.signs box13218_14_gram19_run0 0 0 1 9 (165176446014548) true = box13218_14_gram19_right := by decide +kernel

private def box13218_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram19_left.bind (run row13218Orientation.signs 32 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a164a1a861a361321064a961a8619891a621a6a986a194a861213061a8619891a6a986a194a8616031326061a8619891a6a986a194a981a86160316198a194a981))).map Grid.toRows)
private def box13218_14_gram20_run0 : Option (Grid 12) := box13218_14_gram20_run0Rows.map Grid.ofRows
private theorem box13218_14_gram20_run0_eq : (box13218_14_gram19_left.bind (run row13218Orientation.signs 32 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a164a1a861a361321064a961a8619891a621a6a986a194a861213061a8619891a6a986a194a8616031326061a8619891a6a986a194a981a86160316198a194a981)) = box13218_14_gram20_run0 := by decide +kernel

private def box13218_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram20_run0.bind (run row13218Orientation.signs 32 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a1))).map Grid.toRows)
private def box13218_14_gram20_run32 : Option (Grid 12) := box13218_14_gram20_run32Rows.map Grid.ofRows
private theorem box13218_14_gram20_run32_eq : (box13218_14_gram20_run0.bind (run row13218Orientation.signs 32 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a1)) = box13218_14_gram20_run32 := by decide +kernel

private def box13218_14_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram20_run32.bind (run row13218Orientation.signs 32 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a1))).map Grid.toRows)
private def box13218_14_gram20_run64 : Option (Grid 12) := box13218_14_gram20_run64Rows.map Grid.ofRows
private theorem box13218_14_gram20_run64_eq : (box13218_14_gram20_run32.bind (run row13218Orientation.signs 32 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a1)) = box13218_14_gram20_run64 := by decide +kernel

private def box13218_14_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram20_run64.bind (run row13218Orientation.signs 6 0x632121606320612032106198))).map Grid.toRows)
private def box13218_14_gram20_run96 : Option (Grid 12) := box13218_14_gram20_run96Rows.map Grid.ofRows
private theorem box13218_14_gram20_run96_eq : (box13218_14_gram20_run64.bind (run row13218Orientation.signs 6 0x632121606320612032106198)) = box13218_14_gram20_run96 := by decide +kernel

private theorem box13218_14_gram20_run : box13218_14_gram19_left.bind (run row13218Orientation.signs 102 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a164a1a861a361321064a961a8619891a621a6a986a194a861213061a8619891a6a986a194a8616031326061a8619891a6a986a194a981a86160316198a194a981) = box13218_14_gram20_run96 :=
  run_from_eq row13218Orientation.signs 32 70 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a164a1a861a361321064a961a8619891a621a6a986a194a861213061a8619891a6a986a194a8616031326061a8619891a6a986a194a981a86160316198a194a981 box13218_14_gram20_run0_eq (run_from_eq row13218Orientation.signs 32 38 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a1 box13218_14_gram20_run32_eq (run_from_eq row13218Orientation.signs 32 6 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a1 box13218_14_gram20_run64_eq (box13218_14_gram20_run96_eq)))

def box13218_14_gram20 : Tree 12 := .close 102 0x632121606320612032106198609891a681a690a6a096a98621766194a0847263603276a184a164a1a86190318031603172302130321061a86498619893a691a681a621a68496a19484a164a140a19381a861a3617061a0312130321061a86498619891a681a621a6849684a164a1a8612130321061a86498619891a681a621a68496a986a194603276a184a164a1a861a361321064a961a8619891a621a6a986a194a861213061a8619891a6a986a194a8616031326061a8619891a6a986a194a981a86160316198a194a981
private theorem box13218_14_gram20_checked : box13218_14_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram20_run (by decide +kernel)

private theorem box13218_14_gram21_run : box13218_14_gram19_right.bind (run row13218Orientation.signs 0 0x0) = box13218_14_gram19_right :=
  run_from_zero row13218Orientation.signs 0 box13218_14_gram19_right

private def box13218_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram19_right 0 0 1 8 (143099958150569) false).map Grid.toRows)
private def box13218_14_gram21_left : Option (Grid 12) := box13218_14_gram21_leftRows.map Grid.ofRows
private theorem box13218_14_gram21_left_eq : splitChild? row13218Orientation.signs box13218_14_gram19_right 0 0 1 8 (143099958150569) false = box13218_14_gram21_left := by decide +kernel

private def box13218_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram19_right 0 0 1 8 (143099958150569) true).map Grid.toRows)
private def box13218_14_gram21_right : Option (Grid 12) := box13218_14_gram21_rightRows.map Grid.ofRows
private theorem box13218_14_gram21_right_eq : splitChild? row13218Orientation.signs box13218_14_gram19_right 0 0 1 8 (143099958150569) true = box13218_14_gram21_right := by decide +kernel

private def box13218_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram21_left.bind (run row13218Orientation.signs 18 0x632121303210216361803260613063206098908660323260609890819031619893818031))).map Grid.toRows)
private def box13218_14_gram22_run0 : Option (Grid 12) := box13218_14_gram22_run0Rows.map Grid.ofRows
private theorem box13218_14_gram22_run0_eq : (box13218_14_gram21_left.bind (run row13218Orientation.signs 18 0x632121303210216361803260613063206098908660323260609890819031619893818031)) = box13218_14_gram22_run0 := by decide +kernel

private theorem box13218_14_gram22_run : box13218_14_gram21_left.bind (run row13218Orientation.signs 18 0x632121303210216361803260613063206098908660323260609890819031619893818031) = box13218_14_gram22_run0 :=
  box13218_14_gram22_run0_eq

def box13218_14_gram22 : Tree 12 := .close 18 0x632121303210216361803260613063206098908660323260609890819031619893818031
private theorem box13218_14_gram22_checked : box13218_14_gram22.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram22_run (by decide +kernel)

private def box13218_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram21_right.bind (run row13218Orientation.signs 5 0x9081903187a193818031))).map Grid.toRows)
private def box13218_14_gram23_run0 : Option (Grid 12) := box13218_14_gram23_run0Rows.map Grid.ofRows
private theorem box13218_14_gram23_run0_eq : (box13218_14_gram21_right.bind (run row13218Orientation.signs 5 0x9081903187a193818031)) = box13218_14_gram23_run0 := by decide +kernel

private theorem box13218_14_gram23_run : box13218_14_gram21_right.bind (run row13218Orientation.signs 5 0x9081903187a193818031) = box13218_14_gram23_run0 :=
  box13218_14_gram23_run0_eq

private def box13218_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram23_run0 0 0 1 9 (187252933878527) false).map Grid.toRows)
private def box13218_14_gram23_left : Option (Grid 12) := box13218_14_gram23_leftRows.map Grid.ofRows
private theorem box13218_14_gram23_left_eq : splitChild? row13218Orientation.signs box13218_14_gram23_run0 0 0 1 9 (187252933878527) false = box13218_14_gram23_left := by decide +kernel

private def box13218_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram23_run0 0 0 1 9 (187252933878527) true).map Grid.toRows)
private def box13218_14_gram23_right : Option (Grid 12) := box13218_14_gram23_rightRows.map Grid.ofRows
private theorem box13218_14_gram23_right_eq : splitChild? row13218Orientation.signs box13218_14_gram23_run0 0 0 1 9 (187252933878527) true = box13218_14_gram23_right := by decide +kernel

private def box13218_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram23_left.bind (run row13218Orientation.signs 10 0x3160632060989086603232606198609890819031))).map Grid.toRows)
private def box13218_14_gram24_run0 : Option (Grid 12) := box13218_14_gram24_run0Rows.map Grid.ofRows
private theorem box13218_14_gram24_run0_eq : (box13218_14_gram23_left.bind (run row13218Orientation.signs 10 0x3160632060989086603232606198609890819031)) = box13218_14_gram24_run0 := by decide +kernel

private theorem box13218_14_gram24_run : box13218_14_gram23_left.bind (run row13218Orientation.signs 10 0x3160632060989086603232606198609890819031) = box13218_14_gram24_run0 :=
  box13218_14_gram24_run0_eq

def box13218_14_gram24 : Tree 12 := .close 10 0x3160632060989086603232606198609890819031
private theorem box13218_14_gram24_checked : box13218_14_gram24.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram24_run (by decide +kernel)

private def box13218_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram23_right.bind (run row13218Orientation.signs 11 0x63206098908660323260649860989783849193819031))).map Grid.toRows)
private def box13218_14_gram25_run0 : Option (Grid 12) := box13218_14_gram25_run0Rows.map Grid.ofRows
private theorem box13218_14_gram25_run0_eq : (box13218_14_gram23_right.bind (run row13218Orientation.signs 11 0x63206098908660323260649860989783849193819031)) = box13218_14_gram25_run0 := by decide +kernel

private theorem box13218_14_gram25_run : box13218_14_gram23_right.bind (run row13218Orientation.signs 11 0x63206098908660323260649860989783849193819031) = box13218_14_gram25_run0 :=
  box13218_14_gram25_run0_eq

private def box13218_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram25_run0 0 0 1 8 (154138202082558) false).map Grid.toRows)
private def box13218_14_gram25_left : Option (Grid 12) := box13218_14_gram25_leftRows.map Grid.ofRows
private theorem box13218_14_gram25_left_eq : splitChild? row13218Orientation.signs box13218_14_gram25_run0 0 0 1 8 (154138202082558) false = box13218_14_gram25_left := by decide +kernel

private def box13218_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram25_run0 0 0 1 8 (154138202082558) true).map Grid.toRows)
private def box13218_14_gram25_right : Option (Grid 12) := box13218_14_gram25_rightRows.map Grid.ofRows
private theorem box13218_14_gram25_right_eq : splitChild? row13218Orientation.signs box13218_14_gram25_run0 0 0 1 8 (154138202082558) true = box13218_14_gram25_right := by decide +kernel

private def box13218_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram25_left.bind (run row13218Orientation.signs 8 0x31606320619860986032908180313260))).map Grid.toRows)
private def box13218_14_gram26_run0 : Option (Grid 12) := box13218_14_gram26_run0Rows.map Grid.ofRows
private theorem box13218_14_gram26_run0_eq : (box13218_14_gram25_left.bind (run row13218Orientation.signs 8 0x31606320619860986032908180313260)) = box13218_14_gram26_run0 := by decide +kernel

private theorem box13218_14_gram26_run : box13218_14_gram25_left.bind (run row13218Orientation.signs 8 0x31606320619860986032908180313260) = box13218_14_gram26_run0 :=
  box13218_14_gram26_run0_eq

def box13218_14_gram26 : Tree 12 := .close 8 0x31606320619860986032908180313260
private theorem box13218_14_gram26_checked : box13218_14_gram26.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram26_run (by decide +kernel)

private def box13218_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram25_right.bind (run row13218Orientation.signs 30 0xb297b29597a4976374639263726376a164a197818761436195809380326061306320619860989086a194a96464935092603293814381908180313260))).map Grid.toRows)
private def box13218_14_gram27_run0 : Option (Grid 12) := box13218_14_gram27_run0Rows.map Grid.ofRows
private theorem box13218_14_gram27_run0_eq : (box13218_14_gram25_right.bind (run row13218Orientation.signs 30 0xb297b29597a4976374639263726376a164a197818761436195809380326061306320619860989086a194a96464935092603293814381908180313260)) = box13218_14_gram27_run0 := by decide +kernel

private theorem box13218_14_gram27_run : box13218_14_gram25_right.bind (run row13218Orientation.signs 30 0xb297b29597a4976374639263726376a164a197818761436195809380326061306320619860989086a194a96464935092603293814381908180313260) = box13218_14_gram27_run0 :=
  box13218_14_gram27_run0_eq

def box13218_14_gram27 : Tree 12 := .close 30 0xb297b29597a4976374639263726376a164a197818761436195809380326061306320619860989086a194a96464935092603293814381908180313260
private theorem box13218_14_gram27_checked : box13218_14_gram27.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box13218_14_gram27_run (by decide +kernel)

def box13218_14_gram25 : Tree 12 := .split 11 0x63206098908660323260649860989783849193819031 1 8 (154138202082558) box13218_14_gram26 box13218_14_gram27
private theorem box13218_14_gram25_checked : box13218_14_gram25.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram23_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram25_run box13218_14_gram25_left_eq box13218_14_gram25_right_eq box13218_14_gram26_checked box13218_14_gram27_checked

def box13218_14_gram23 : Tree 12 := .split 5 0x9081903187a193818031 1 9 (187252933878527) box13218_14_gram24 box13218_14_gram25
private theorem box13218_14_gram23_checked : box13218_14_gram23.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram23_run box13218_14_gram23_left_eq box13218_14_gram23_right_eq box13218_14_gram24_checked box13218_14_gram25_checked

def box13218_14_gram21 : Tree 12 := .split 0 0x0 1 8 (143099958150569) box13218_14_gram22 box13218_14_gram23
private theorem box13218_14_gram21_checked : box13218_14_gram21.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram21_run box13218_14_gram21_left_eq box13218_14_gram21_right_eq box13218_14_gram22_checked box13218_14_gram23_checked

def box13218_14_gram19 : Tree 12 := .split 1 0x61a8 1 9 (165176446014548) box13218_14_gram20 box13218_14_gram21
private theorem box13218_14_gram19_checked : box13218_14_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box13218_14_gram19_run box13218_14_gram19_left_eq box13218_14_gram19_right_eq box13218_14_gram20_checked box13218_14_gram21_checked

private def box13218_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram18_right.bind (run row13218Orientation.signs 32 0x64a8649891a68496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a864988496649884966498849661a8649861988431))).map Grid.toRows)
private def box13218_14_gram28_run0 : Option (Grid 12) := box13218_14_gram28_run0Rows.map Grid.ofRows
private theorem box13218_14_gram28_run0_eq : (box13218_14_gram18_right.bind (run row13218Orientation.signs 32 0x64a8649891a68496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a864988496649884966498849661a8649861988431)) = box13218_14_gram28_run0 := by decide +kernel

private def box13218_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram28_run0.bind (run row13218Orientation.signs 2 0x64a86498))).map Grid.toRows)
private def box13218_14_gram28_run32 : Option (Grid 12) := box13218_14_gram28_run32Rows.map Grid.ofRows
private theorem box13218_14_gram28_run32_eq : (box13218_14_gram28_run0.bind (run row13218Orientation.signs 2 0x64a86498)) = box13218_14_gram28_run32 := by decide +kernel

private theorem box13218_14_gram28_run : box13218_14_gram18_right.bind (run row13218Orientation.signs 34 0x64a8649891a68496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a864988496649884966498849661a8649861988431) = box13218_14_gram28_run32 :=
  run_from_eq row13218Orientation.signs 32 2 0x64a8649891a68496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a864988496649884966498849661a8649861988431 box13218_14_gram28_run0_eq (box13218_14_gram28_run32_eq)

private def box13218_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram28_run32 0 0 1 9 (172459286914971) false).map Grid.toRows)
private def box13218_14_gram28_left : Option (Grid 12) := box13218_14_gram28_leftRows.map Grid.ofRows
private theorem box13218_14_gram28_left_eq : splitChild? row13218Orientation.signs box13218_14_gram28_run32 0 0 1 9 (172459286914971) false = box13218_14_gram28_left := by decide +kernel

private def box13218_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram28_run32 0 0 1 9 (172459286914971) true).map Grid.toRows)
private def box13218_14_gram28_right : Option (Grid 12) := box13218_14_gram28_rightRows.map Grid.ofRows
private theorem box13218_14_gram28_right_eq : splitChild? row13218Orientation.signs box13218_14_gram28_run32 0 0 1 9 (172459286914971) true = box13218_14_gram28_right := by decide +kernel

private def box13218_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram28_left.bind (run row13218Orientation.signs 4 0xa196a1866194a964))).map Grid.toRows)
private def box13218_14_gram29_run0 : Option (Grid 12) := box13218_14_gram29_run0Rows.map Grid.ofRows
private theorem box13218_14_gram29_run0_eq : (box13218_14_gram28_left.bind (run row13218Orientation.signs 4 0xa196a1866194a964)) = box13218_14_gram29_run0 := by decide +kernel

private theorem box13218_14_gram29_run : box13218_14_gram28_left.bind (run row13218Orientation.signs 4 0xa196a1866194a964) = box13218_14_gram29_run0 :=
  box13218_14_gram29_run0_eq

def box13218_14_gram29 : Tree 12 := .close 4 0xa196a1866194a964
private theorem box13218_14_gram29_checked : box13218_14_gram29.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram29_run (by decide +kernel)

private def box13218_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram28_right.bind (run row13218Orientation.signs 1 0x9341))).map Grid.toRows)
private def box13218_14_gram30_run0 : Option (Grid 12) := box13218_14_gram30_run0Rows.map Grid.ofRows
private theorem box13218_14_gram30_run0_eq : (box13218_14_gram28_right.bind (run row13218Orientation.signs 1 0x9341)) = box13218_14_gram30_run0 := by decide +kernel

private theorem box13218_14_gram30_run : box13218_14_gram28_right.bind (run row13218Orientation.signs 1 0x9341) = box13218_14_gram30_run0 :=
  box13218_14_gram30_run0_eq

private def box13218_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram30_run0 0 0 1 8 (185248597070198) false).map Grid.toRows)
private def box13218_14_gram30_left : Option (Grid 12) := box13218_14_gram30_leftRows.map Grid.ofRows
private theorem box13218_14_gram30_left_eq : splitChild? row13218Orientation.signs box13218_14_gram30_run0 0 0 1 8 (185248597070198) false = box13218_14_gram30_left := by decide +kernel

private def box13218_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram30_run0 0 0 1 8 (185248597070198) true).map Grid.toRows)
private def box13218_14_gram30_right : Option (Grid 12) := box13218_14_gram30_rightRows.map Grid.ofRows
private theorem box13218_14_gram30_right_eq : splitChild? row13218Orientation.signs box13218_14_gram30_run0 0 0 1 8 (185248597070198) true = box13218_14_gram30_right := by decide +kernel

private def box13218_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram30_left.bind (run row13218Orientation.signs 32 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a8649884966498849664a86498a8968496a964603164a86498a8968496a964763164a8649861988496))).map Grid.toRows)
private def box13218_14_gram31_run0 : Option (Grid 12) := box13218_14_gram31_run0Rows.map Grid.ofRows
private theorem box13218_14_gram31_run0_eq : (box13218_14_gram30_left.bind (run row13218Orientation.signs 32 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a8649884966498849664a86498a8968496a964603164a86498a8968496a964763164a8649861988496)) = box13218_14_gram31_run0 := by decide +kernel

private def box13218_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram31_run0.bind (run row13218Orientation.signs 20 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496))).map Grid.toRows)
private def box13218_14_gram31_run32 : Option (Grid 12) := box13218_14_gram31_run32Rows.map Grid.ofRows
private theorem box13218_14_gram31_run32_eq : (box13218_14_gram31_run0.bind (run row13218Orientation.signs 20 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496)) = box13218_14_gram31_run32 := by decide +kernel

private theorem box13218_14_gram31_run : box13218_14_gram30_left.bind (run row13218Orientation.signs 52 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a8649884966498849664a86498a8968496a964603164a86498a8968496a964763164a8649861988496) = box13218_14_gram31_run32 :=
  run_from_eq row13218Orientation.signs 32 20 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a8649884966498849664a86498a8968496a964603164a86498a8968496a964763164a8649861988496 box13218_14_gram31_run0_eq (box13218_14_gram31_run32_eq)

private def box13218_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram31_run32 0 0 1 9 (190894354328738) false).map Grid.toRows)
private def box13218_14_gram31_left : Option (Grid 12) := box13218_14_gram31_leftRows.map Grid.ofRows
private theorem box13218_14_gram31_left_eq : splitChild? row13218Orientation.signs box13218_14_gram31_run32 0 0 1 9 (190894354328738) false = box13218_14_gram31_left := by decide +kernel

private def box13218_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_14_gram31_run32 0 0 1 9 (190894354328738) true).map Grid.toRows)
private def box13218_14_gram31_right : Option (Grid 12) := box13218_14_gram31_rightRows.map Grid.ofRows
private theorem box13218_14_gram31_right_eq : splitChild? row13218Orientation.signs box13218_14_gram31_run32 0 0 1 9 (190894354328738) true = box13218_14_gram31_right := by decide +kernel

private def box13218_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram31_left.bind (run row13218Orientation.signs 11 0x41a884a681a6a896a18661a4a194a964649393814381))).map Grid.toRows)
private def box13218_14_gram32_run0 : Option (Grid 12) := box13218_14_gram32_run0Rows.map Grid.ofRows
private theorem box13218_14_gram32_run0_eq : (box13218_14_gram31_left.bind (run row13218Orientation.signs 11 0x41a884a681a6a896a18661a4a194a964649393814381)) = box13218_14_gram32_run0 := by decide +kernel

private theorem box13218_14_gram32_run : box13218_14_gram31_left.bind (run row13218Orientation.signs 11 0x41a884a681a6a896a18661a4a194a964649393814381) = box13218_14_gram32_run0 :=
  box13218_14_gram32_run0_eq

def box13218_14_gram32 : Tree 12 := .close 11 0x41a884a681a6a896a18661a4a194a964649393814381
private theorem box13218_14_gram32_checked : box13218_14_gram32.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box13218_14_gram32_run (by decide +kernel)

private def box13218_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram31_right.bind (run row13218Orientation.signs 32 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184a96493646493216343613260213064a861a86398a8968496a194a96493646493603243616031326064a863986198a8968496a964649360329381438193413260))).map Grid.toRows)
private def box13218_14_gram33_run0 : Option (Grid 12) := box13218_14_gram33_run0Rows.map Grid.ofRows
private theorem box13218_14_gram33_run0_eq : (box13218_14_gram31_right.bind (run row13218Orientation.signs 32 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184a96493646493216343613260213064a861a86398a8968496a194a96493646493603243616031326064a863986198a8968496a964649360329381438193413260)) = box13218_14_gram33_run0 := by decide +kernel

private def box13218_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram33_run0.bind (run row13218Orientation.signs 32 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184))).map Grid.toRows)
private def box13218_14_gram33_run32 : Option (Grid 12) := box13218_14_gram33_run32Rows.map Grid.ofRows
private theorem box13218_14_gram33_run32_eq : (box13218_14_gram33_run0.bind (run row13218Orientation.signs 32 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184)) = box13218_14_gram33_run32 := by decide +kernel

private def box13218_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram33_run32.bind (run row13218Orientation.signs 13 0x76212130321072b9b29597a461a4649374839763926372637163))).map Grid.toRows)
private def box13218_14_gram33_run64 : Option (Grid 12) := box13218_14_gram33_run64Rows.map Grid.ofRows
private theorem box13218_14_gram33_run64_eq : (box13218_14_gram33_run32.bind (run row13218Orientation.signs 13 0x76212130321072b9b29597a461a4649374839763926372637163)) = box13218_14_gram33_run64 := by decide +kernel

private theorem box13218_14_gram33_run : box13218_14_gram31_right.bind (run row13218Orientation.signs 77 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184a96493646493216343613260213064a861a86398a8968496a194a96493646493603243616031326064a863986198a8968496a964649360329381438193413260) = box13218_14_gram33_run64 :=
  run_from_eq row13218Orientation.signs 32 45 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184a96493646493216343613260213064a861a86398a8968496a194a96493646493603243616031326064a863986198a8968496a964649360329381438193413260 box13218_14_gram33_run0_eq (run_from_eq row13218Orientation.signs 32 13 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184 box13218_14_gram33_run32_eq (box13218_14_gram33_run64_eq))

def box13218_14_gram33 : Tree 12 := .close 77 0x76212130321072b9b29597a461a464937483976392637263716321639732613287a176a17461436132612130321061a86398a89684966194a184a964936464937263216376a143612130321064a861a86398a896849697a4a184a96493646493216343613260213064a861a86398a8968496a194a96493646493603243616031326064a863986198a8968496a964649360329381438193413260
private theorem box13218_14_gram33_checked : box13218_14_gram33.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box13218_14_gram33_run (by decide +kernel)

def box13218_14_gram31 : Tree 12 := .split 52 0x849664a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a86498a8968496a96464a8649884966498849664a86498a8968496a964603164a86498a8968496a964763164a8649861988496 1 9 (190894354328738) box13218_14_gram32 box13218_14_gram33
private theorem box13218_14_gram31_checked : box13218_14_gram31.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box13218_14_gram31_run box13218_14_gram31_left_eq box13218_14_gram31_right_eq box13218_14_gram32_checked box13218_14_gram33_checked

private def box13218_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_14_gram30_right.bind (run row13218Orientation.signs 5 0x86946493938143818431))).map Grid.toRows)
private def box13218_14_gram34_run0 : Option (Grid 12) := box13218_14_gram34_run0Rows.map Grid.ofRows
private theorem box13218_14_gram34_run0_eq : (box13218_14_gram30_right.bind (run row13218Orientation.signs 5 0x86946493938143818431)) = box13218_14_gram34_run0 := by decide +kernel

private theorem box13218_14_gram34_run : box13218_14_gram30_right.bind (run row13218Orientation.signs 5 0x86946493938143818431) = box13218_14_gram34_run0 :=
  box13218_14_gram34_run0_eq

def box13218_14_gram34 : Tree 12 := .close 5 0x86946493938143818431
private theorem box13218_14_gram34_checked : box13218_14_gram34.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box13218_14_gram34_run (by decide +kernel)

def box13218_14_gram30 : Tree 12 := .split 1 0x9341 1 8 (185248597070198) box13218_14_gram31 box13218_14_gram34
private theorem box13218_14_gram30_checked : box13218_14_gram30.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram30_run box13218_14_gram30_left_eq box13218_14_gram30_right_eq box13218_14_gram31_checked box13218_14_gram34_checked

def box13218_14_gram28 : Tree 12 := .split 34 0x64a8649891a68496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a86498849664a864988496649884966498849661a8649861988431 1 9 (172459286914971) box13218_14_gram29 box13218_14_gram30
private theorem box13218_14_gram28_checked : box13218_14_gram28.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram28_run box13218_14_gram28_left_eq box13218_14_gram28_right_eq box13218_14_gram29_checked box13218_14_gram30_checked

def box13218_14_gram18 : Tree 12 := .split 0 0x0 1 8 (165176446014548) box13218_14_gram19 box13218_14_gram28
private theorem box13218_14_gram18_checked : box13218_14_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram18_run box13218_14_gram18_left_eq box13218_14_gram18_right_eq box13218_14_gram19_checked box13218_14_gram28_checked

def box13218_14_gram16 : Tree 12 := .split 0 0x0 1 9 (121023470286590) box13218_14_gram17 box13218_14_gram18
private theorem box13218_14_gram16_checked : box13218_14_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_14_gram16_run box13218_14_gram16_left_eq box13218_14_gram16_right_eq box13218_14_gram17_checked box13218_14_gram18_checked

def box13218_14_gram0 : Tree 12 := .split 9 0x64a36173a263a06365926032326021303210 1 8 (121023470286590) box13218_14_gram1 box13218_14_gram16
private theorem box13218_14_gram0_checked : box13218_14_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_14_start = true :=
  Tree.checkToFrom_split_eq box13218_14_gram0_run box13218_14_gram0_left_eq box13218_14_gram0_right_eq box13218_14_gram1_checked box13218_14_gram16_checked

def box13218_14 : CoherenceTree 12 := .box box13218_14_gram0

theorem box13218_14_checked : box13218_14.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13218_14_gram0)
    box13218_14_start_eq box13218_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
