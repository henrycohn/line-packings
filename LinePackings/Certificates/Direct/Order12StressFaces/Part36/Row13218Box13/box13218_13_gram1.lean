module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Box13.Bounds

/-! # Gram checks for row 13218 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13218_13_gram1_run : box13218_13_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_13_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_13_gram0_left

private def box13218_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram0_left 0 0 1 9 (120321873988820) false).map Grid.toRows)
private def box13218_13_gram1_left : Option (Grid 12) := box13218_13_gram1_leftRows.map Grid.ofRows
private theorem box13218_13_gram1_left_eq : splitChild? row13218Orientation.signs box13218_13_gram0_left 0 0 1 9 (120321873988820) false = box13218_13_gram1_left := by decide +kernel

private def box13218_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram0_left 0 0 1 9 (120321873988820) true).map Grid.toRows)
private def box13218_13_gram1_right : Option (Grid 12) := box13218_13_gram1_rightRows.map Grid.ofRows
private theorem box13218_13_gram1_right_eq : splitChild? row13218Orientation.signs box13218_13_gram0_left 0 0 1 9 (120321873988820) true = box13218_13_gram1_right := by decide +kernel

private def box13218_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram1_left.bind (run row13218Orientation.signs 32 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032a861a361603132606130619891a6a98681a3a861a36160316130619891a6a98681a361a36032a861a36160313260619881a3a361603161a3a981a861a3616198))).map Grid.toRows)
private def box13218_13_gram2_run0 : Option (Grid 12) := box13218_13_gram2_run0Rows.map Grid.ofRows
private theorem box13218_13_gram2_run0_eq : (box13218_13_gram1_left.bind (run row13218Orientation.signs 32 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032a861a361603132606130619891a6a98681a3a861a36160316130619891a6a98681a361a36032a861a36160313260619881a3a361603161a3a981a861a3616198)) = box13218_13_gram2_run0 := by decide +kernel

private def box13218_13_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram2_run0.bind (run row13218Orientation.signs 16 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032))).map Grid.toRows)
private def box13218_13_gram2_run32 : Option (Grid 12) := box13218_13_gram2_run32Rows.map Grid.ofRows
private theorem box13218_13_gram2_run32_eq : (box13218_13_gram2_run0.bind (run row13218Orientation.signs 16 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032)) = box13218_13_gram2_run32 := by decide +kernel

private theorem box13218_13_gram2_run : box13218_13_gram1_left.bind (run row13218Orientation.signs 48 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032a861a361603132606130619891a6a98681a3a861a36160316130619891a6a98681a361a36032a861a36160313260619881a3a361603161a3a981a861a3616198) = box13218_13_gram2_run32 :=
  run_from_eq row13218Orientation.signs 32 16 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032a861a361603132606130619891a6a98681a3a861a36160316130619891a6a98681a361a36032a861a36160313260619881a3a361603161a3a981a861a3616198 box13218_13_gram2_run0_eq (box13218_13_gram2_run32_eq)

def box13218_13_gram2 : Tree 12 := .close 48 0x98616120619891a621a6a986a291a861603161302130619891a6a98681a36032a861a361603132606130619891a6a98681a3a861a36160316130619891a6a98681a361a36032a861a36160313260619881a3a361603161a3a981a861a3616198
private theorem box13218_13_gram2_checked : box13218_13_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram2_run (by decide +kernel)

private theorem box13218_13_gram3_run : box13218_13_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_13_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_13_gram1_right

private def box13218_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram1_right 0 0 1 9 (164640929912196) false).map Grid.toRows)
private def box13218_13_gram3_left : Option (Grid 12) := box13218_13_gram3_leftRows.map Grid.ofRows
private theorem box13218_13_gram3_left_eq : splitChild? row13218Orientation.signs box13218_13_gram1_right 0 0 1 9 (164640929912196) false = box13218_13_gram3_left := by decide +kernel

private def box13218_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram1_right 0 0 1 9 (164640929912196) true).map Grid.toRows)
private def box13218_13_gram3_right : Option (Grid 12) := box13218_13_gram3_rightRows.map Grid.ofRows
private theorem box13218_13_gram3_right_eq : splitChild? row13218Orientation.signs box13218_13_gram1_right 0 0 1 9 (164640929912196) true = box13218_13_gram3_right := by decide +kernel

private def box13218_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram3_left.bind (run row13218Orientation.signs 10 0xa194a981a194a981a194a9819031a1948491a981))).map Grid.toRows)
private def box13218_13_gram4_run0 : Option (Grid 12) := box13218_13_gram4_run0Rows.map Grid.ofRows
private theorem box13218_13_gram4_run0_eq : (box13218_13_gram3_left.bind (run row13218Orientation.signs 10 0xa194a981a194a981a194a9819031a1948491a981)) = box13218_13_gram4_run0 := by decide +kernel

private theorem box13218_13_gram4_run : box13218_13_gram3_left.bind (run row13218Orientation.signs 10 0xa194a981a194a981a194a9819031a1948491a981) = box13218_13_gram4_run0 :=
  box13218_13_gram4_run0_eq

private def box13218_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram4_run0 0 0 1 8 (76002818065444) false).map Grid.toRows)
private def box13218_13_gram4_left : Option (Grid 12) := box13218_13_gram4_leftRows.map Grid.ofRows
private theorem box13218_13_gram4_left_eq : splitChild? row13218Orientation.signs box13218_13_gram4_run0 0 0 1 8 (76002818065444) false = box13218_13_gram4_left := by decide +kernel

private def box13218_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram4_run0 0 0 1 8 (76002818065444) true).map Grid.toRows)
private def box13218_13_gram4_right : Option (Grid 12) := box13218_13_gram4_rightRows.map Grid.ofRows
private theorem box13218_13_gram4_right_eq : splitChild? row13218Orientation.signs box13218_13_gram4_run0 0 0 1 8 (76002818065444) true = box13218_13_gram4_right := by decide +kernel

private def box13218_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram4_left.bind (run row13218Orientation.signs 32 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6a19481a361a380737163603287a176a1a981a381a0814081a8619041603140313260431061986098a19481a361a380738491a981a38143819081708140818731))).map Grid.toRows)
private def box13218_13_gram5_run0 : Option (Grid 12) := box13218_13_gram5_run0Rows.map Grid.ofRows
private theorem box13218_13_gram5_run0_eq : (box13218_13_gram4_left.bind (run row13218Orientation.signs 32 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6a19481a361a380737163603287a176a1a981a381a0814081a8619041603140313260431061986098a19481a361a380738491a981a38143819081708140818731)) = box13218_13_gram5_run0 := by decide +kernel

private def box13218_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram5_run0.bind (run row13218Orientation.signs 28 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6))).map Grid.toRows)
private def box13218_13_gram5_run32 : Option (Grid 12) := box13218_13_gram5_run32Rows.map Grid.ofRows
private theorem box13218_13_gram5_run32_eq : (box13218_13_gram5_run0.bind (run row13218Orientation.signs 28 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6)) = box13218_13_gram5_run32 := by decide +kernel

private theorem box13218_13_gram5_run : box13218_13_gram4_left.bind (run row13218Orientation.signs 60 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6a19481a361a380737163603287a176a1a981a381a0814081a8619041603140313260431061986098a19481a361a380738491a981a38143819081708140818731) = box13218_13_gram5_run32 :=
  run_from_eq row13218Orientation.signs 32 28 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6a19481a361a380737163603287a176a1a981a381a0814081a8619041603140313260431061986098a19481a361a380738491a981a38143819081708140818731 box13218_13_gram5_run0_eq (box13218_13_gram5_run32_eq)

def box13218_13_gram5 : Tree 12 := .close 60 0x32612130612032106198609821a690a6a19481a361a38073603287a1a981a381a081a86170619041873160313260a23021306198609890a6a19481a361a380737163603287a176a1a981a381a0814081a8619041603140313260431061986098a19481a361a380738491a981a38143819081708140818731
private theorem box13218_13_gram5_checked : box13218_13_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram5_run (by decide +kernel)

private def box13218_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram4_right.bind (run row13218Orientation.signs 24 0x92319321216021306120321093a621a6603260313260a23061a8a194a981a081a861a361603161a86198a194a9818031))).map Grid.toRows)
private def box13218_13_gram6_run0 : Option (Grid 12) := box13218_13_gram6_run0Rows.map Grid.ofRows
private theorem box13218_13_gram6_run0_eq : (box13218_13_gram4_right.bind (run row13218Orientation.signs 24 0x92319321216021306120321093a621a6603260313260a23061a8a194a981a081a861a361603161a86198a194a9818031)) = box13218_13_gram6_run0 := by decide +kernel

private theorem box13218_13_gram6_run : box13218_13_gram4_right.bind (run row13218Orientation.signs 24 0x92319321216021306120321093a621a6603260313260a23061a8a194a981a081a861a361603161a86198a194a9818031) = box13218_13_gram6_run0 :=
  box13218_13_gram6_run0_eq

def box13218_13_gram6 : Tree 12 := .close 24 0x92319321216021306120321093a621a6603260313260a23061a8a194a981a081a861a361603161a86198a194a9818031
private theorem box13218_13_gram6_checked : box13218_13_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_13_gram6_run (by decide +kernel)

def box13218_13_gram4 : Tree 12 := .split 10 0xa194a981a194a981a194a9819031a1948491a981 1 8 (76002818065444) box13218_13_gram5 box13218_13_gram6
private theorem box13218_13_gram4_checked : box13218_13_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_13_gram4_run box13218_13_gram4_left_eq box13218_13_gram4_right_eq box13218_13_gram5_checked box13218_13_gram6_checked

private def box13218_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram3_right.bind (run row13218Orientation.signs 3 0x903143919381))).map Grid.toRows)
private def box13218_13_gram7_run0 : Option (Grid 12) := box13218_13_gram7_run0Rows.map Grid.ofRows
private theorem box13218_13_gram7_run0_eq : (box13218_13_gram3_right.bind (run row13218Orientation.signs 3 0x903143919381)) = box13218_13_gram7_run0 := by decide +kernel

private theorem box13218_13_gram7_run : box13218_13_gram3_right.bind (run row13218Orientation.signs 3 0x903143919381) = box13218_13_gram7_run0 :=
  box13218_13_gram7_run0_eq

private def box13218_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram7_run0 0 0 1 8 (76002818065444) false).map Grid.toRows)
private def box13218_13_gram7_left : Option (Grid 12) := box13218_13_gram7_leftRows.map Grid.ofRows
private theorem box13218_13_gram7_left_eq : splitChild? row13218Orientation.signs box13218_13_gram7_run0 0 0 1 8 (76002818065444) false = box13218_13_gram7_left := by decide +kernel

private def box13218_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram7_run0 0 0 1 8 (76002818065444) true).map Grid.toRows)
private def box13218_13_gram7_right : Option (Grid 12) := box13218_13_gram7_rightRows.map Grid.ofRows
private theorem box13218_13_gram7_right_eq : splitChild? row13218Orientation.signs box13218_13_gram7_run0 0 0 1 8 (76002818065444) true = box13218_13_gram7_right := by decide +kernel

private def box13218_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram7_left.bind (run row13218Orientation.signs 32 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3a38193819081408190318490a18491848073408187319031849091848073876360324081903184906398918481a361838073a381938190817081408187318431))).map Grid.toRows)
private def box13218_13_gram8_run0 : Option (Grid 12) := box13218_13_gram8_run0Rows.map Grid.ofRows
private theorem box13218_13_gram8_run0_eq : (box13218_13_gram7_left.bind (run row13218Orientation.signs 32 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3a38193819081408190318490a18491848073408187319031849091848073876360324081903184906398918481a361838073a381938190817081408187318431)) = box13218_13_gram8_run0 := by decide +kernel

private def box13218_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram8_run0.bind (run row13218Orientation.signs 32 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3))).map Grid.toRows)
private def box13218_13_gram8_run32 : Option (Grid 12) := box13218_13_gram8_run32Rows.map Grid.ofRows
private theorem box13218_13_gram8_run32_eq : (box13218_13_gram8_run0.bind (run row13218Orientation.signs 32 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3)) = box13218_13_gram8_run32 := by decide +kernel

private def box13218_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram8_run32.bind (run row13218Orientation.signs 32 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a38073))).map Grid.toRows)
private def box13218_13_gram8_run64 : Option (Grid 12) := box13218_13_gram8_run64Rows.map Grid.ofRows
private theorem box13218_13_gram8_run64_eq : (box13218_13_gram8_run32.bind (run row13218Orientation.signs 32 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a38073)) = box13218_13_gram8_run64 := by decide +kernel

private def box13218_13_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram8_run64.bind (run row13218Orientation.signs 26 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a08190819031))).map Grid.toRows)
private def box13218_13_gram8_run96 : Option (Grid 12) := box13218_13_gram8_run96Rows.map Grid.ofRows
private theorem box13218_13_gram8_run96_eq : (box13218_13_gram8_run64.bind (run row13218Orientation.signs 26 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a08190819031)) = box13218_13_gram8_run96 := by decide +kernel

private theorem box13218_13_gram8_run : box13218_13_gram7_left.bind (run row13218Orientation.signs 122 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3a38193819081408190318490a18491848073408187319031849091848073876360324081903184906398918481a361838073a381938190817081408187318431) = box13218_13_gram8_run96 :=
  run_from_eq row13218Orientation.signs 32 90 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3a38193819081408190318490a18491848073408187319031849091848073876360324081903184906398918481a361838073a381938190817081408187318431 box13218_13_gram8_run0_eq (run_from_eq row13218Orientation.signs 32 58 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3 box13218_13_gram8_run32_eq (run_from_eq row13218Orientation.signs 32 26 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a38073 box13218_13_gram8_run64_eq (box13218_13_gram8_run96_eq)))

def box13218_13_gram8 : Tree 12 := .close 122 0x81969184816361323261849021306120321021a6a2636032a2302130612032106398609821a6a1846032a3819381a081908190318490a2302130612032106398609821a6a184918481a3807387636032a3819381a081908140818731903184903260a2306130213063986098a184918481a3807387636032a3819381a08190814081873190318490326063986098a184918481a3807387636032a381938190814081873190318490326063986098a184918481a3a38193819081408190318490a18491848073408187319031849091848073876360324081903184906398918481a361838073a381938190817081408187318431
private theorem box13218_13_gram8_checked : box13218_13_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram8_run (by decide +kernel)

private def box13218_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram7_right.bind (run row13218Orientation.signs 5 0x50626098903193818031))).map Grid.toRows)
private def box13218_13_gram9_run0 : Option (Grid 12) := box13218_13_gram9_run0Rows.map Grid.ofRows
private theorem box13218_13_gram9_run0_eq : (box13218_13_gram7_right.bind (run row13218Orientation.signs 5 0x50626098903193818031)) = box13218_13_gram9_run0 := by decide +kernel

private theorem box13218_13_gram9_run : box13218_13_gram7_right.bind (run row13218Orientation.signs 5 0x50626098903193818031) = box13218_13_gram9_run0 :=
  box13218_13_gram9_run0_eq

private def box13218_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram9_run0 0 0 1 9 (186800457873884) false).map Grid.toRows)
private def box13218_13_gram9_left : Option (Grid 12) := box13218_13_gram9_leftRows.map Grid.ofRows
private theorem box13218_13_gram9_left_eq : splitChild? row13218Orientation.signs box13218_13_gram9_run0 0 0 1 9 (186800457873884) false = box13218_13_gram9_left := by decide +kernel

private def box13218_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram9_run0 0 0 1 9 (186800457873884) true).map Grid.toRows)
private def box13218_13_gram9_right : Option (Grid 12) := box13218_13_gram9_rightRows.map Grid.ofRows
private theorem box13218_13_gram9_right_eq : splitChild? row13218Orientation.signs box13218_13_gram9_run0 0 0 1 9 (186800457873884) true = box13218_13_gram9_right := by decide +kernel

private def box13218_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram9_left.bind (run row13218Orientation.signs 6 0x603232606098603290313260))).map Grid.toRows)
private def box13218_13_gram10_run0 : Option (Grid 12) := box13218_13_gram10_run0Rows.map Grid.ofRows
private theorem box13218_13_gram10_run0_eq : (box13218_13_gram9_left.bind (run row13218Orientation.signs 6 0x603232606098603290313260)) = box13218_13_gram10_run0 := by decide +kernel

private theorem box13218_13_gram10_run : box13218_13_gram9_left.bind (run row13218Orientation.signs 6 0x603232606098603290313260) = box13218_13_gram10_run0 :=
  box13218_13_gram10_run0_eq

private def box13218_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram10_run0 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box13218_13_gram10_left : Option (Grid 12) := box13218_13_gram10_leftRows.map Grid.ofRows
private theorem box13218_13_gram10_left_eq : splitChild? row13218Orientation.signs box13218_13_gram10_run0 0 0 1 8 (98162346027132) false = box13218_13_gram10_left := by decide +kernel

private def box13218_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram10_run0 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box13218_13_gram10_right : Option (Grid 12) := box13218_13_gram10_rightRows.map Grid.ofRows
private theorem box13218_13_gram10_right_eq : splitChild? row13218Orientation.signs box13218_13_gram10_run0 0 0 1 8 (98162346027132) true = box13218_13_gram10_right := by decide +kernel

private def box13218_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram10_left.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031))).map Grid.toRows)
private def box13218_13_gram11_run0 : Option (Grid 12) := box13218_13_gram11_run0Rows.map Grid.ofRows
private theorem box13218_13_gram11_run0_eq : (box13218_13_gram10_left.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031)) = box13218_13_gram11_run0 := by decide +kernel

private theorem box13218_13_gram11_run : box13218_13_gram10_left.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031) = box13218_13_gram11_run0 :=
  box13218_13_gram11_run0_eq

def box13218_13_gram11 : Tree 12 := .close 7 0x6130632061986098908690818031
private theorem box13218_13_gram11_checked : box13218_13_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram11_run (by decide +kernel)

private def box13218_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram10_right.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031))).map Grid.toRows)
private def box13218_13_gram12_run0 : Option (Grid 12) := box13218_13_gram12_run0Rows.map Grid.ofRows
private theorem box13218_13_gram12_run0_eq : (box13218_13_gram10_right.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031)) = box13218_13_gram12_run0 := by decide +kernel

private theorem box13218_13_gram12_run : box13218_13_gram10_right.bind (run row13218Orientation.signs 7 0x6130632061986098908690818031) = box13218_13_gram12_run0 :=
  box13218_13_gram12_run0_eq

def box13218_13_gram12 : Tree 12 := .close 7 0x6130632061986098908690818031
private theorem box13218_13_gram12_checked : box13218_13_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box13218_13_gram12_run (by decide +kernel)

def box13218_13_gram10 : Tree 12 := .split 6 0x603232606098603290313260 1 8 (98162346027132) box13218_13_gram11 box13218_13_gram12
private theorem box13218_13_gram10_checked : box13218_13_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box13218_13_gram10_run box13218_13_gram10_left_eq box13218_13_gram10_right_eq box13218_13_gram11_checked box13218_13_gram12_checked

private def box13218_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram9_right.bind (run row13218Orientation.signs 3 0x509284919031))).map Grid.toRows)
private def box13218_13_gram13_run0 : Option (Grid 12) := box13218_13_gram13_run0Rows.map Grid.ofRows
private theorem box13218_13_gram13_run0_eq : (box13218_13_gram9_right.bind (run row13218Orientation.signs 3 0x509284919031)) = box13218_13_gram13_run0 := by decide +kernel

private theorem box13218_13_gram13_run : box13218_13_gram9_right.bind (run row13218Orientation.signs 3 0x509284919031) = box13218_13_gram13_run0 :=
  box13218_13_gram13_run0_eq

private def box13218_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram13_run0 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box13218_13_gram13_left : Option (Grid 12) := box13218_13_gram13_leftRows.map Grid.ofRows
private theorem box13218_13_gram13_left_eq : splitChild? row13218Orientation.signs box13218_13_gram13_run0 0 0 1 8 (98162346027132) false = box13218_13_gram13_left := by decide +kernel

private def box13218_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_13_gram13_run0 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box13218_13_gram13_right : Option (Grid 12) := box13218_13_gram13_rightRows.map Grid.ofRows
private theorem box13218_13_gram13_right_eq : splitChild? row13218Orientation.signs box13218_13_gram13_run0 0 0 1 8 (98162346027132) true = box13218_13_gram13_right := by decide +kernel

private def box13218_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram13_left.bind (run row13218Orientation.signs 32 0x432042868261824142608240213061204210321021a6428642b5a184648054806180a260a23021306498a0846032a3814381849032606398619860989381908140818031))).map Grid.toRows)
private def box13218_13_gram14_run0 : Option (Grid 12) := box13218_13_gram14_run0Rows.map Grid.ofRows
private theorem box13218_13_gram14_run0_eq : (box13218_13_gram13_left.bind (run row13218Orientation.signs 32 0x432042868261824142608240213061204210321021a6428642b5a184648054806180a260a23021306498a0846032a3814381849032606398619860989381908140818031)) = box13218_13_gram14_run0 := by decide +kernel

private def box13218_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram14_run0.bind (run row13218Orientation.signs 2 0x43204286))).map Grid.toRows)
private def box13218_13_gram14_run32 : Option (Grid 12) := box13218_13_gram14_run32Rows.map Grid.ofRows
private theorem box13218_13_gram14_run32_eq : (box13218_13_gram14_run0.bind (run row13218Orientation.signs 2 0x43204286)) = box13218_13_gram14_run32 := by decide +kernel

private theorem box13218_13_gram14_run : box13218_13_gram13_left.bind (run row13218Orientation.signs 34 0x432042868261824142608240213061204210321021a6428642b5a184648054806180a260a23021306498a0846032a3814381849032606398619860989381908140818031) = box13218_13_gram14_run32 :=
  run_from_eq row13218Orientation.signs 32 2 0x432042868261824142608240213061204210321021a6428642b5a184648054806180a260a23021306498a0846032a3814381849032606398619860989381908140818031 box13218_13_gram14_run0_eq (box13218_13_gram14_run32_eq)

def box13218_13_gram14 : Tree 12 := .close 34 0x432042868261824142608240213061204210321021a6428642b5a184648054806180a260a23021306498a0846032a3814381849032606398619860989381908140818031
private theorem box13218_13_gram14_checked : box13218_13_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box13218_13_gram14_run (by decide +kernel)

private def box13218_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_13_gram13_right.bind (run row13218Orientation.signs 17 0x60212160213061203210216360323260613021306032326063206198609890818031))).map Grid.toRows)
private def box13218_13_gram15_run0 : Option (Grid 12) := box13218_13_gram15_run0Rows.map Grid.ofRows
private theorem box13218_13_gram15_run0_eq : (box13218_13_gram13_right.bind (run row13218Orientation.signs 17 0x60212160213061203210216360323260613021306032326063206198609890818031)) = box13218_13_gram15_run0 := by decide +kernel

private theorem box13218_13_gram15_run : box13218_13_gram13_right.bind (run row13218Orientation.signs 17 0x60212160213061203210216360323260613021306032326063206198609890818031) = box13218_13_gram15_run0 :=
  box13218_13_gram15_run0_eq

def box13218_13_gram15 : Tree 12 := .close 17 0x60212160213061203210216360323260613021306032326063206198609890818031
private theorem box13218_13_gram15_checked : box13218_13_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box13218_13_gram15_run (by decide +kernel)

def box13218_13_gram13 : Tree 12 := .split 3 0x509284919031 1 8 (98162346027132) box13218_13_gram14 box13218_13_gram15
private theorem box13218_13_gram13_checked : box13218_13_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram13_run box13218_13_gram13_left_eq box13218_13_gram13_right_eq box13218_13_gram14_checked box13218_13_gram15_checked

def box13218_13_gram9 : Tree 12 := .split 5 0x50626098903193818031 1 9 (186800457873884) box13218_13_gram10 box13218_13_gram13
private theorem box13218_13_gram9_checked : box13218_13_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram9_run box13218_13_gram9_left_eq box13218_13_gram9_right_eq box13218_13_gram10_checked box13218_13_gram13_checked

def box13218_13_gram7 : Tree 12 := .split 3 0x903143919381 1 8 (76002818065444) box13218_13_gram8 box13218_13_gram9
private theorem box13218_13_gram7_checked : box13218_13_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram7_run box13218_13_gram7_left_eq box13218_13_gram7_right_eq box13218_13_gram8_checked box13218_13_gram9_checked

def box13218_13_gram3 : Tree 12 := .split 0 0x0 1 9 (164640929912196) box13218_13_gram4 box13218_13_gram7
private theorem box13218_13_gram3_checked : box13218_13_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_13_gram3_run box13218_13_gram3_left_eq box13218_13_gram3_right_eq box13218_13_gram4_checked box13218_13_gram7_checked

def box13218_13_gram1 : Tree 12 := .split 0 0x0 1 9 (120321873988820) box13218_13_gram2 box13218_13_gram3
theorem box13218_13_gram1_checked : box13218_13_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_13_gram1_run box13218_13_gram1_left_eq box13218_13_gram1_right_eq box13218_13_gram2_checked box13218_13_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
