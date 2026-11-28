module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box12.Bounds

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram57_right.bind (run row27658Orientation.signs 5 0x21308073437032707310))).map Grid.toRows)
private def box27658_12_gram67_run0 : Option (Grid 12) := box27658_12_gram67_run0Rows.map Grid.ofRows
private theorem box27658_12_gram67_run0_eq : (box27658_12_gram57_right.bind (run row27658Orientation.signs 5 0x21308073437032707310)) = box27658_12_gram67_run0 := by decide +kernel

private theorem box27658_12_gram67_run : box27658_12_gram57_right.bind (run row27658Orientation.signs 5 0x21308073437032707310) = box27658_12_gram67_run0 :=
  box27658_12_gram67_run0_eq

private def box27658_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram67_run0 0 0 1 7 (-109600109298413) false).map Grid.toRows)
private def box27658_12_gram67_left : Option (Grid 12) := box27658_12_gram67_leftRows.map Grid.ofRows
private theorem box27658_12_gram67_left_eq : splitChild? row27658Orientation.signs box27658_12_gram67_run0 0 0 1 7 (-109600109298413) false = box27658_12_gram67_left := by decide +kernel

private def box27658_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram67_run0 0 0 1 7 (-109600109298413) true).map Grid.toRows)
private def box27658_12_gram67_right : Option (Grid 12) := box27658_12_gram67_rightRows.map Grid.ofRows
private theorem box27658_12_gram67_right_eq : splitChild? row27658Orientation.signs box27658_12_gram67_run0 0 0 1 7 (-109600109298413) true = box27658_12_gram67_right := by decide +kernel

private def box27658_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram67_left.bind (run row27658Orientation.signs 32 0x9053b2819540914065bab6a5b593b1939173905397409540217490534051b29092704270974095409140b083657350739053425140515341504140319540b384957382737632547143718271507132707310))).map Grid.toRows)
private def box27658_12_gram68_run0 : Option (Grid 12) := box27658_12_gram68_run0Rows.map Grid.ofRows
private theorem box27658_12_gram68_run0_eq : (box27658_12_gram67_left.bind (run row27658Orientation.signs 32 0x9053b2819540914065bab6a5b593b1939173905397409540217490534051b29092704270974095409140b083657350739053425140515341504140319540b384957382737632547143718271507132707310)) = box27658_12_gram68_run0 := by decide +kernel

private def box27658_12_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram68_run0.bind (run row27658Orientation.signs 9 0x9053b2819540914065bab6a5b593b1939173))).map Grid.toRows)
private def box27658_12_gram68_run32 : Option (Grid 12) := box27658_12_gram68_run32Rows.map Grid.ofRows
private theorem box27658_12_gram68_run32_eq : (box27658_12_gram68_run0.bind (run row27658Orientation.signs 9 0x9053b2819540914065bab6a5b593b1939173)) = box27658_12_gram68_run32 := by decide +kernel

private theorem box27658_12_gram68_run : box27658_12_gram67_left.bind (run row27658Orientation.signs 41 0x9053b2819540914065bab6a5b593b1939173905397409540217490534051b29092704270974095409140b083657350739053425140515341504140319540b384957382737632547143718271507132707310) = box27658_12_gram68_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x9053b2819540914065bab6a5b593b1939173905397409540217490534051b29092704270974095409140b083657350739053425140515341504140319540b384957382737632547143718271507132707310 box27658_12_gram68_run0_eq (box27658_12_gram68_run32_eq)

private def box27658_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram68_run32 0 0 0 7 (86490602357453) false).map Grid.toRows)
private def box27658_12_gram68_left : Option (Grid 12) := box27658_12_gram68_leftRows.map Grid.ofRows
private theorem box27658_12_gram68_left_eq : splitChild? row27658Orientation.signs box27658_12_gram68_run32 0 0 0 7 (86490602357453) false = box27658_12_gram68_left := by decide +kernel

private def box27658_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram68_run32 0 0 0 7 (86490602357453) true).map Grid.toRows)
private def box27658_12_gram68_right : Option (Grid 12) := box27658_12_gram68_rightRows.map Grid.ofRows
private theorem box27658_12_gram68_right_eq : splitChild? row27658Orientation.signs box27658_12_gram68_run32 0 0 0 7 (86490602357453) true = box27658_12_gram68_right := by decide +kernel

private def box27658_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram68_left.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b193657352735073905376326132b281405153414031b6212170954021306397b296b6a5b3849174b1936573827391736173807350739253763261324371327097407310))).map Grid.toRows)
private def box27658_12_gram69_run0 : Option (Grid 12) := box27658_12_gram69_run0Rows.map Grid.ofRows
private theorem box27658_12_gram69_run0_eq : (box27658_12_gram68_left.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b193657352735073905376326132b281405153414031b6212170954021306397b296b6a5b3849174b1936573827391736173807350739253763261324371327097407310)) = box27658_12_gram69_run0 := by decide +kernel

private def box27658_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram69_run0.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b1936573))).map Grid.toRows)
private def box27658_12_gram69_run32 : Option (Grid 12) := box27658_12_gram69_run32Rows.map Grid.ofRows
private theorem box27658_12_gram69_run32_eq : (box27658_12_gram69_run0.bind (run row27658Orientation.signs 32 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b1936573)) = box27658_12_gram69_run32 := by decide +kernel

private def box27658_12_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram69_run32.bind (run row27658Orientation.signs 25 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632))).map Grid.toRows)
private def box27658_12_gram69_run64 : Option (Grid 12) := box27658_12_gram69_run64Rows.map Grid.ofRows
private theorem box27658_12_gram69_run64_eq : (box27658_12_gram69_run32.bind (run row27658Orientation.signs 25 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632)) = box27658_12_gram69_run64 := by decide +kernel

private theorem box27658_12_gram69_run : box27658_12_gram68_left.bind (run row27658Orientation.signs 89 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b193657352735073905376326132b281405153414031b6212170954021306397b296b6a5b3849174b1936573827391736173807350739253763261324371327097407310) = box27658_12_gram69_run64 :=
  run_from_eq row27658Orientation.signs 32 57 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b193657352735073905376326132b281405153414031b6212170954021306397b296b6a5b3849174b1936573827391736173807350739253763261324371327097407310 box27658_12_gram69_run0_eq (run_from_eq row27658Orientation.signs 32 25 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b1936573 box27658_12_gram69_run32_eq (box27658_12_gram69_run64_eq))

def box27658_12_gram69 : Tree 12 := .close 89 0xb1a2b182a15282b1b281b1a7a796a296b7a5b2a5a975a175a265b593b19365739173a763a753765392539562a35263527632a321b7409740954065baa3b96397a9b6b6a5a2659174b593b083657392539053b3527632b261a3514051b6219740954065ba6397b296b6a5a165b593b193657352735073905376326132b281405153414031b6212170954021306397b296b6a5b3849174b1936573827391736173807350739253763261324371327097407310
private theorem box27658_12_gram69_checked : box27658_12_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram69_run (by decide +kernel)

private def box27658_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram68_right.bind (run row27658Orientation.signs 29 0xa763a753a35263527632a261534165baa3b96397a9b6b6a5b695a165b59395736573527361732173a15276326132437153414370327097407310))).map Grid.toRows)
private def box27658_12_gram70_run0 : Option (Grid 12) := box27658_12_gram70_run0Rows.map Grid.ofRows
private theorem box27658_12_gram70_run0_eq : (box27658_12_gram68_right.bind (run row27658Orientation.signs 29 0xa763a753a35263527632a261534165baa3b96397a9b6b6a5b695a165b59395736573527361732173a15276326132437153414370327097407310)) = box27658_12_gram70_run0 := by decide +kernel

private theorem box27658_12_gram70_run : box27658_12_gram68_right.bind (run row27658Orientation.signs 29 0xa763a753a35263527632a261534165baa3b96397a9b6b6a5b695a165b59395736573527361732173a15276326132437153414370327097407310) = box27658_12_gram70_run0 :=
  box27658_12_gram70_run0_eq

def box27658_12_gram70 : Tree 12 := .close 29 0xa763a753a35263527632a261534165baa3b96397a9b6b6a5b695a165b59395736573527361732173a15276326132437153414370327097407310
private theorem box27658_12_gram70_checked : box27658_12_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram70_run (by decide +kernel)

def box27658_12_gram68 : Tree 12 := .split 41 0x9053b2819540914065bab6a5b593b1939173905397409540217490534051b29092704270974095409140b083657350739053425140515341504140319540b384957382737632547143718271507132707310 0 7 (86490602357453) box27658_12_gram69 box27658_12_gram70
private theorem box27658_12_gram68_checked : box27658_12_gram68.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram68_run box27658_12_gram68_left_eq box27658_12_gram68_right_eq box27658_12_gram69_checked box27658_12_gram70_checked

private def box27658_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram67_right.bind (run row27658Orientation.signs 13 0x954090539540b083507353414031b384b1848471547143715071))).map Grid.toRows)
private def box27658_12_gram71_run0 : Option (Grid 12) := box27658_12_gram71_run0Rows.map Grid.ofRows
private theorem box27658_12_gram71_run0_eq : (box27658_12_gram67_right.bind (run row27658Orientation.signs 13 0x954090539540b083507353414031b384b1848471547143715071)) = box27658_12_gram71_run0 := by decide +kernel

private theorem box27658_12_gram71_run : box27658_12_gram67_right.bind (run row27658Orientation.signs 13 0x954090539540b083507353414031b384b1848471547143715071) = box27658_12_gram71_run0 :=
  box27658_12_gram71_run0_eq

private def box27658_12_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram71_run0 0 0 0 7 (86490602357453) false).map Grid.toRows)
private def box27658_12_gram71_left : Option (Grid 12) := box27658_12_gram71_leftRows.map Grid.ofRows
private theorem box27658_12_gram71_left_eq : splitChild? row27658Orientation.signs box27658_12_gram71_run0 0 0 0 7 (86490602357453) false = box27658_12_gram71_left := by decide +kernel

private def box27658_12_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram71_run0 0 0 0 7 (86490602357453) true).map Grid.toRows)
private def box27658_12_gram71_right : Option (Grid 12) := box27658_12_gram71_rightRows.map Grid.ofRows
private theorem box27658_12_gram71_right_eq : splitChild? row27658Orientation.signs box27658_12_gram71_run0 0 0 0 7 (86490602357453) true = box27658_12_gram71_right := by decide +kernel

private def box27658_12_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram71_left.bind (run row27658Orientation.signs 32 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b6219270974095409174b19391739053b281974095409174b1939173905365324051534197409540b38491749053613243718271527150714071b29092703270217097407310))).map Grid.toRows)
private def box27658_12_gram72_run0 : Option (Grid 12) := box27658_12_gram72_run0Rows.map Grid.ofRows
private theorem box27658_12_gram72_run0_eq : (box27658_12_gram71_left.bind (run row27658Orientation.signs 32 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b6219270974095409174b19391739053b281974095409174b1939173905365324051534197409540b38491749053613243718271527150714071b29092703270217097407310)) = box27658_12_gram72_run0 := by decide +kernel

private def box27658_12_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram72_run0.bind (run row27658Orientation.signs 32 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b62192709740))).map Grid.toRows)
private def box27658_12_gram72_run32 : Option (Grid 12) := box27658_12_gram72_run32Rows.map Grid.ofRows
private theorem box27658_12_gram72_run32_eq : (box27658_12_gram72_run0.bind (run row27658Orientation.signs 32 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b62192709740)) = box27658_12_gram72_run32 := by decide +kernel

private def box27658_12_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram72_run32.bind (run row27658Orientation.signs 19 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296))).map Grid.toRows)
private def box27658_12_gram72_run64 : Option (Grid 12) := box27658_12_gram72_run64Rows.map Grid.ofRows
private theorem box27658_12_gram72_run64_eq : (box27658_12_gram72_run32.bind (run row27658Orientation.signs 19 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296)) = box27658_12_gram72_run64 := by decide +kernel

private theorem box27658_12_gram72_run : box27658_12_gram71_left.bind (run row27658Orientation.signs 83 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b6219270974095409174b19391739053b281974095409174b1939173905365324051534197409540b38491749053613243718271527150714071b29092703270217097407310) = box27658_12_gram72_run64 :=
  run_from_eq row27658Orientation.signs 32 51 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b6219270974095409174b19391739053b281974095409174b1939173905365324051534197409540b38491749053613243718271527150714071b29092703270217097407310 box27658_12_gram72_run0_eq (run_from_eq row27658Orientation.signs 32 19 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b62192709740 box27658_12_gram72_run32_eq (box27658_12_gram72_run64_eq))

private def box27658_12_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram72_run64 0 0 1 7 (-106833044371281) false).map Grid.toRows)
private def box27658_12_gram72_left : Option (Grid 12) := box27658_12_gram72_leftRows.map Grid.ofRows
private theorem box27658_12_gram72_left_eq : splitChild? row27658Orientation.signs box27658_12_gram72_run64 0 0 1 7 (-106833044371281) false = box27658_12_gram72_left := by decide +kernel

private def box27658_12_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram72_run64 0 0 1 7 (-106833044371281) true).map Grid.toRows)
private def box27658_12_gram72_right : Option (Grid 12) := box27658_12_gram72_rightRows.map Grid.ofRows
private theorem box27658_12_gram72_right_eq : splitChild? row27658Orientation.signs box27658_12_gram72_run64 0 0 1 7 (-106833044371281) true = box27658_12_gram72_right := by decide +kernel

private def box27658_12_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram72_left.bind (run row27658Orientation.signs 31 0x9562954065bab5939253905340515341b6219540b296b6a5b384b184b19391739053615265326132b2818471547143718271527150714071327021707310))).map Grid.toRows)
private def box27658_12_gram73_run0 : Option (Grid 12) := box27658_12_gram73_run0Rows.map Grid.ofRows
private theorem box27658_12_gram73_run0_eq : (box27658_12_gram72_left.bind (run row27658Orientation.signs 31 0x9562954065bab5939253905340515341b6219540b296b6a5b384b184b19391739053615265326132b2818471547143718271527150714071327021707310)) = box27658_12_gram73_run0 := by decide +kernel

private theorem box27658_12_gram73_run : box27658_12_gram72_left.bind (run row27658Orientation.signs 31 0x9562954065bab5939253905340515341b6219540b296b6a5b384b184b19391739053615265326132b2818471547143718271527150714071327021707310) = box27658_12_gram73_run0 :=
  box27658_12_gram73_run0_eq

def box27658_12_gram73 : Tree 12 := .close 31 0x9562954065bab5939253905340515341b6219540b296b6a5b384b184b19391739053615265326132b2818471547143718271527150714071327021707310
private theorem box27658_12_gram73_checked : box27658_12_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram72_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram73_run (by decide +kernel)

private def box27658_12_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram72_right.bind (run row27658Orientation.signs 25 0x9562954065bab6a5b593925390535341b6219540b296b6a5b38461526532b281547143718271527150714071b62121707310))).map Grid.toRows)
private def box27658_12_gram74_run0 : Option (Grid 12) := box27658_12_gram74_run0Rows.map Grid.ofRows
private theorem box27658_12_gram74_run0_eq : (box27658_12_gram72_right.bind (run row27658Orientation.signs 25 0x9562954065bab6a5b593925390535341b6219540b296b6a5b38461526532b281547143718271527150714071b62121707310)) = box27658_12_gram74_run0 := by decide +kernel

private theorem box27658_12_gram74_run : box27658_12_gram72_right.bind (run row27658Orientation.signs 25 0x9562954065bab6a5b593925390535341b6219540b296b6a5b38461526532b281547143718271527150714071b62121707310) = box27658_12_gram74_run0 :=
  box27658_12_gram74_run0_eq

def box27658_12_gram74 : Tree 12 := .close 25 0x9562954065bab6a5b593925390535341b6219540b296b6a5b38461526532b281547143718271527150714071b62121707310
private theorem box27658_12_gram74_checked : box27658_12_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram72_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram74_run (by decide +kernel)

def box27658_12_gram72 : Tree 12 := .split 83 0x65bab621b296b6a5b62165bab296b6a5b62165bab296b6a5b593b281b6219270954065bab296b6a5b593b19391739053b281b62165bab296b6a59174b62192709740954065bab296b621b296b593b193b281b621b2969174b19391739053b281b6219270974095409174b19391739053b281974095409174b1939173905365324051534197409540b38491749053613243718271527150714071b29092703270217097407310 1 7 (-106833044371281) box27658_12_gram73 box27658_12_gram74
private theorem box27658_12_gram72_checked : box27658_12_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram71_left = true :=
  Tree.checkToFrom_split_eq box27658_12_gram72_run box27658_12_gram72_left_eq box27658_12_gram72_right_eq box27658_12_gram73_checked box27658_12_gram74_checked

private def box27658_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram71_right.bind (run row27658Orientation.signs 32 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593b19391739053653297409540914065bab6a5b5935273905365326132507153414031b2909270974095402130b384827352736173507390534371507132707310))).map Grid.toRows)
private def box27658_12_gram75_run0 : Option (Grid 12) := box27658_12_gram75_run0Rows.map Grid.ofRows
private theorem box27658_12_gram75_run0_eq : (box27658_12_gram71_right.bind (run row27658Orientation.signs 32 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593b19391739053653297409540914065bab6a5b5935273905365326132507153414031b2909270974095402130b384827352736173507390534371507132707310)) = box27658_12_gram75_run0 := by decide +kernel

private def box27658_12_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram75_run0.bind (run row27658Orientation.signs 21 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593))).map Grid.toRows)
private def box27658_12_gram75_run32 : Option (Grid 12) := box27658_12_gram75_run32Rows.map Grid.ofRows
private theorem box27658_12_gram75_run32_eq : (box27658_12_gram75_run0.bind (run row27658Orientation.signs 21 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593)) = box27658_12_gram75_run32 := by decide +kernel

private theorem box27658_12_gram75_run : box27658_12_gram71_right.bind (run row27658Orientation.signs 53 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593b19391739053653297409540914065bab6a5b5935273905365326132507153414031b2909270974095402130b384827352736173507390534371507132707310) = box27658_12_gram75_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593b19391739053653297409540914065bab6a5b5935273905365326132507153414031b2909270974095402130b384827352736173507390534371507132707310 box27658_12_gram75_run0_eq (box27658_12_gram75_run32_eq)

private def box27658_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram75_run32 0 0 1 7 (-106833044371281) false).map Grid.toRows)
private def box27658_12_gram75_left : Option (Grid 12) := box27658_12_gram75_leftRows.map Grid.ofRows
private theorem box27658_12_gram75_left_eq : splitChild? row27658Orientation.signs box27658_12_gram75_run32 0 0 1 7 (-106833044371281) false = box27658_12_gram75_left := by decide +kernel

private def box27658_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram75_run32 0 0 1 7 (-106833044371281) true).map Grid.toRows)
private def box27658_12_gram75_right : Option (Grid 12) := box27658_12_gram75_rightRows.map Grid.ofRows
private theorem box27658_12_gram75_right_eq : splitChild? row27658Orientation.signs box27658_12_gram75_run32 0 0 1 7 (-106833044371281) true = box27658_12_gram75_right := by decide +kernel

private def box27658_12_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram75_left.bind (run row27658Orientation.signs 32 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a35276325341a321b790217097409540213065baa3b9a3976397a9b6b6a5b695a265a165b08365738273527361738073507390537632547143715071407132707310))).map Grid.toRows)
private def box27658_12_gram76_run0 : Option (Grid 12) := box27658_12_gram76_run0Rows.map Grid.ofRows
private theorem box27658_12_gram76_run0_eq : (box27658_12_gram75_left.bind (run row27658Orientation.signs 32 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a35276325341a321b790217097409540213065baa3b9a3976397a9b6b6a5b695a265a165b08365738273527361738073507390537632547143715071407132707310)) = box27658_12_gram76_run0 := by decide +kernel

private def box27658_12_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram76_run0.bind (run row27658Orientation.signs 16 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a352))).map Grid.toRows)
private def box27658_12_gram76_run32 : Option (Grid 12) := box27658_12_gram76_run32Rows.map Grid.ofRows
private theorem box27658_12_gram76_run32_eq : (box27658_12_gram76_run0.bind (run row27658Orientation.signs 16 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a352)) = box27658_12_gram76_run32 := by decide +kernel

private theorem box27658_12_gram76_run : box27658_12_gram75_left.bind (run row27658Orientation.signs 48 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a35276325341a321b790217097409540213065baa3b9a3976397a9b6b6a5b695a265a165b08365738273527361738073507390537632547143715071407132707310) = box27658_12_gram76_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a35276325341a321b790217097409540213065baa3b9a3976397a9b6b6a5b695a265a165b08365738273527361738073507390537632547143715071407132707310 box27658_12_gram76_run0_eq (box27658_12_gram76_run32_eq)

def box27658_12_gram76 : Tree 12 := .close 48 0x52bab287b5a6a296b7a5b6a5b2a5b695a975b59365735273a763a7539253a35276325341a321b790217097409540213065baa3b9a3976397a9b6b6a5b695a265a165b08365738273527361738073507390537632547143715071407132707310
private theorem box27658_12_gram76_checked : box27658_12_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram75_left = true :=
  Tree.checkToFrom_close_eq box27658_12_gram76_run (by decide +kernel)

private def box27658_12_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram75_right.bind (run row27658Orientation.signs 23 0x95636352954065bab59353414031b6219540b296b184b1939173b2818471547143718271527150714071b6212170))).map Grid.toRows)
private def box27658_12_gram77_run0 : Option (Grid 12) := box27658_12_gram77_run0Rows.map Grid.ofRows
private theorem box27658_12_gram77_run0_eq : (box27658_12_gram75_right.bind (run row27658Orientation.signs 23 0x95636352954065bab59353414031b6219540b296b184b1939173b2818471547143718271527150714071b6212170)) = box27658_12_gram77_run0 := by decide +kernel

private theorem box27658_12_gram77_run : box27658_12_gram75_right.bind (run row27658Orientation.signs 23 0x95636352954065bab59353414031b6219540b296b184b1939173b2818471547143718271527150714071b6212170) = box27658_12_gram77_run0 :=
  box27658_12_gram77_run0_eq

def box27658_12_gram77 : Tree 12 := .close 23 0x95636352954065bab59353414031b6219540b296b184b1939173b2818471547143718271527150714071b6212170
private theorem box27658_12_gram77_checked : box27658_12_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram75_right = true :=
  Tree.checkToFrom_close_eq box27658_12_gram77_run (by decide +kernel)

def box27658_12_gram75 : Tree 12 := .split 53 0x974065bab621b296b6a5b69565bab695b593b193917392539053b28192709740954065bab6959174b593b19391739053653297409540914065bab6a5b5935273905365326132507153414031b2909270974095402130b384827352736173507390534371507132707310 1 7 (-106833044371281) box27658_12_gram76 box27658_12_gram77
private theorem box27658_12_gram75_checked : box27658_12_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram71_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram75_run box27658_12_gram75_left_eq box27658_12_gram75_right_eq box27658_12_gram76_checked box27658_12_gram77_checked

def box27658_12_gram71 : Tree 12 := .split 13 0x954090539540b083507353414031b384b1848471547143715071 0 7 (86490602357453) box27658_12_gram72 box27658_12_gram75
private theorem box27658_12_gram71_checked : box27658_12_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram67_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram71_run box27658_12_gram71_left_eq box27658_12_gram71_right_eq box27658_12_gram72_checked box27658_12_gram75_checked

def box27658_12_gram67 : Tree 12 := .split 5 0x21308073437032707310 1 7 (-109600109298413) box27658_12_gram68 box27658_12_gram71
theorem box27658_12_gram67_checked : box27658_12_gram67.checkToFrom row27658Orientation.signs (fun _ => false) box27658_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box27658_12_gram67_run box27658_12_gram67_left_eq box27658_12_gram67_right_eq box27658_12_gram68_checked box27658_12_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
