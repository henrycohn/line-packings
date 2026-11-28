module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box11.Bounds

/-! # Gram checks for row 27696 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b2))).map Grid.toRows)
private def box27696_11_gram1_run0 : Option (Grid 12) := box27696_11_gram1_run0Rows.map Grid.ofRows
private theorem box27696_11_gram1_run0_eq : (box27696_11_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b2)) = box27696_11_gram1_run0 := by decide +kernel

private theorem box27696_11_gram1_run : box27696_11_gram0_left.bind (run row27696Orientation.signs 5 0x73b842b7b397b79676b2) = box27696_11_gram1_run0 :=
  box27696_11_gram1_run0_eq

private def box27696_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram1_run0 0 0 6 7 (81549813874489) false).map Grid.toRows)
private def box27696_11_gram1_left : Option (Grid 12) := box27696_11_gram1_leftRows.map Grid.ofRows
private theorem box27696_11_gram1_left_eq : splitChild? row27696Orientation.signs box27696_11_gram1_run0 0 0 6 7 (81549813874489) false = box27696_11_gram1_left := by decide +kernel

private def box27696_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram1_run0 0 0 6 7 (81549813874489) true).map Grid.toRows)
private def box27696_11_gram1_right : Option (Grid 12) := box27696_11_gram1_rightRows.map Grid.ofRows
private theorem box27696_11_gram1_right_eq : splitChild? row27696Orientation.signs box27696_11_gram1_run0 0 0 6 7 (81549813874489) true = box27696_11_gram1_right := by decide +kernel

private def box27696_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram1_left.bind (run row27696Orientation.signs 1 0xb576))).map Grid.toRows)
private def box27696_11_gram2_run0 : Option (Grid 12) := box27696_11_gram2_run0Rows.map Grid.ofRows
private theorem box27696_11_gram2_run0_eq : (box27696_11_gram1_left.bind (run row27696Orientation.signs 1 0xb576)) = box27696_11_gram2_run0 := by decide +kernel

private theorem box27696_11_gram2_run : box27696_11_gram1_left.bind (run row27696Orientation.signs 1 0xb576) = box27696_11_gram2_run0 :=
  box27696_11_gram2_run0_eq

private def box27696_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram2_run0 0 0 7 11 (-137508298003984) false).map Grid.toRows)
private def box27696_11_gram2_left : Option (Grid 12) := box27696_11_gram2_leftRows.map Grid.ofRows
private theorem box27696_11_gram2_left_eq : splitChild? row27696Orientation.signs box27696_11_gram2_run0 0 0 7 11 (-137508298003984) false = box27696_11_gram2_left := by decide +kernel

private def box27696_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram2_run0 0 0 7 11 (-137508298003984) true).map Grid.toRows)
private def box27696_11_gram2_right : Option (Grid 12) := box27696_11_gram2_rightRows.map Grid.ofRows
private theorem box27696_11_gram2_right_eq : splitChild? row27696Orientation.signs box27696_11_gram2_run0 0 0 7 11 (-137508298003984) true = box27696_11_gram2_right := by decide +kernel

private def box27696_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7))).map Grid.toRows)
private def box27696_11_gram3_run0 : Option (Grid 12) := box27696_11_gram3_run0Rows.map Grid.ofRows
private theorem box27696_11_gram3_run0_eq : (box27696_11_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7)) = box27696_11_gram3_run0 := by decide +kernel

private theorem box27696_11_gram3_run : box27696_11_gram2_left.bind (run row27696Orientation.signs 2 0x412042b7) = box27696_11_gram3_run0 :=
  box27696_11_gram3_run0_eq

def box27696_11_gram3 : Tree 12 := .close 2 0x412042b7
private theorem box27696_11_gram3_checked : box27696_11_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram3_run (by decide +kernel)

private def box27696_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram2_right.bind (run row27696Orientation.signs 32 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a89563758563985375ba85a9b58795b698a5a89563758563985375ba85a9b58795b6985385a96375985375ba85a9b587a895985385ba75bab58798a585ba75baa8b7))).map Grid.toRows)
private def box27696_11_gram4_run0 : Option (Grid 12) := box27696_11_gram4_run0Rows.map Grid.ofRows
private theorem box27696_11_gram4_run0_eq : (box27696_11_gram2_right.bind (run row27696Orientation.signs 32 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a89563758563985375ba85a9b58795b698a5a89563758563985375ba85a9b58795b6985385a96375985375ba85a9b587a895985385ba75bab58798a585ba75baa8b7)) = box27696_11_gram4_run0 := by decide +kernel

private def box27696_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram4_run0.bind (run row27696Orientation.signs 17 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a895))).map Grid.toRows)
private def box27696_11_gram4_run32 : Option (Grid 12) := box27696_11_gram4_run32Rows.map Grid.ofRows
private theorem box27696_11_gram4_run32_eq : (box27696_11_gram4_run0.bind (run row27696Orientation.signs 17 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a895)) = box27696_11_gram4_run32 := by decide +kernel

private theorem box27696_11_gram4_run : box27696_11_gram2_right.bind (run row27696Orientation.signs 49 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a89563758563985375ba85a9b58795b698a5a89563758563985375ba85a9b58795b6985385a96375985375ba85a9b587a895985385ba75bab58798a585ba75baa8b7) = box27696_11_gram4_run32 :=
  run_from_eq row27696Orientation.signs 32 17 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a89563758563985375ba85a9b58795b698a5a89563758563985375ba85a9b58795b6985385a96375985375ba85a9b587a895985385ba75bab58798a585ba75baa8b7 box27696_11_gram4_run0_eq (box27696_11_gram4_run32_eq)

private def box27696_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram4_run32 0 0 6 7 (59706764300263) false).map Grid.toRows)
private def box27696_11_gram4_left : Option (Grid 12) := box27696_11_gram4_leftRows.map Grid.ofRows
private theorem box27696_11_gram4_left_eq : splitChild? row27696Orientation.signs box27696_11_gram4_run32 0 0 6 7 (59706764300263) false = box27696_11_gram4_left := by decide +kernel

private def box27696_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_11_gram4_run32 0 0 6 7 (59706764300263) true).map Grid.toRows)
private def box27696_11_gram4_right : Option (Grid 12) := box27696_11_gram4_rightRows.map Grid.ofRows
private theorem box27696_11_gram4_right_eq : splitChild? row27696Orientation.signs box27696_11_gram4_run32 0 0 6 7 (59706764300263) true = box27696_11_gram4_right := by decide +kernel

private def box27696_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram4_left.bind (run row27696Orientation.signs 4 0xb387b39663757365))).map Grid.toRows)
private def box27696_11_gram5_run0 : Option (Grid 12) := box27696_11_gram5_run0Rows.map Grid.ofRows
private theorem box27696_11_gram5_run0_eq : (box27696_11_gram4_left.bind (run row27696Orientation.signs 4 0xb387b39663757365)) = box27696_11_gram5_run0 := by decide +kernel

private theorem box27696_11_gram5_run : box27696_11_gram4_left.bind (run row27696Orientation.signs 4 0xb387b39663757365) = box27696_11_gram5_run0 :=
  box27696_11_gram5_run0_eq

def box27696_11_gram5 : Tree 12 := .close 4 0xb387b39663757365
private theorem box27696_11_gram5_checked : box27696_11_gram5.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27696_11_gram5_run (by decide +kernel)

private def box27696_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram4_right.bind (run row27696Orientation.signs 32 0x97659573975375ba73b85397b796b596b39695766375975373b8b396637575ba73b8b398b58798758563985375ba85a9b58797b695b6537698a5a895637585639853))).map Grid.toRows)
private def box27696_11_gram6_run0 : Option (Grid 12) := box27696_11_gram6_run0Rows.map Grid.ofRows
private theorem box27696_11_gram6_run0_eq : (box27696_11_gram4_right.bind (run row27696Orientation.signs 32 0x97659573975375ba73b85397b796b596b39695766375975373b8b396637575ba73b8b398b58798758563985375ba85a9b58797b695b6537698a5a895637585639853)) = box27696_11_gram6_run0 := by decide +kernel

private def box27696_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram6_run0.bind (run row27696Orientation.signs 1 0x9765))).map Grid.toRows)
private def box27696_11_gram6_run32 : Option (Grid 12) := box27696_11_gram6_run32Rows.map Grid.ofRows
private theorem box27696_11_gram6_run32_eq : (box27696_11_gram6_run0.bind (run row27696Orientation.signs 1 0x9765)) = box27696_11_gram6_run32 := by decide +kernel

private theorem box27696_11_gram6_run : box27696_11_gram4_right.bind (run row27696Orientation.signs 33 0x97659573975375ba73b85397b796b596b39695766375975373b8b396637575ba73b8b398b58798758563985375ba85a9b58797b695b6537698a5a895637585639853) = box27696_11_gram6_run32 :=
  run_from_eq row27696Orientation.signs 32 1 0x97659573975375ba73b85397b796b596b39695766375975373b8b396637575ba73b8b398b58798758563985375ba85a9b58797b695b6537698a5a895637585639853 box27696_11_gram6_run0_eq (box27696_11_gram6_run32_eq)

def box27696_11_gram6 : Tree 12 := .close 33 0x97659573975375ba73b85397b796b596b39695766375975373b8b396637575ba73b8b398b58798758563985375ba85a9b58797b695b6537698a5a895637585639853
private theorem box27696_11_gram6_checked : box27696_11_gram6.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram6_run (by decide +kernel)

def box27696_11_gram4 : Tree 12 := .split 49 0x75ba85a9b58795b698a5a89563758563985375ba85a9985385a9b58795b698a5a89563758563985375ba85a9b58795b698a5a89563758563985375ba85a9b58795b6985385a96375985375ba85a9b587a895985385ba75bab58798a585ba75baa8b7 6 7 (59706764300263) box27696_11_gram5 box27696_11_gram6
private theorem box27696_11_gram4_checked : box27696_11_gram4.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box27696_11_gram4_run box27696_11_gram4_left_eq box27696_11_gram4_right_eq box27696_11_gram5_checked box27696_11_gram6_checked

def box27696_11_gram2 : Tree 12 := .split 1 0xb576 7 11 (-137508298003984) box27696_11_gram3 box27696_11_gram4
private theorem box27696_11_gram2_checked : box27696_11_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram2_run box27696_11_gram2_left_eq box27696_11_gram2_right_eq box27696_11_gram3_checked box27696_11_gram4_checked

private def box27696_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram1_right.bind (run row27696Orientation.signs 32 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b1435175ba85a973b8a8b754b784a7b397a39797b6b796a8959875a47571b461849853975376b185ba75baa3b8a8b764b797b695b654b6b7967186b576b17661846472))).map Grid.toRows)
private def box27696_11_gram7_run0 : Option (Grid 12) := box27696_11_gram7_run0Rows.map Grid.ofRows
private theorem box27696_11_gram7_run0_eq : (box27696_11_gram1_right.bind (run row27696Orientation.signs 32 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b1435175ba85a973b8a8b754b784a7b397a39797b6b796a8959875a47571b461849853975376b185ba75baa3b8a8b764b797b695b654b6b7967186b576b17661846472)) = box27696_11_gram7_run0 := by decide +kernel

private def box27696_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_11_gram7_run0.bind (run row27696Orientation.signs 28 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b14351))).map Grid.toRows)
private def box27696_11_gram7_run32 : Option (Grid 12) := box27696_11_gram7_run32Rows.map Grid.ofRows
private theorem box27696_11_gram7_run32_eq : (box27696_11_gram7_run0.bind (run row27696Orientation.signs 28 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b14351)) = box27696_11_gram7_run32 := by decide +kernel

private theorem box27696_11_gram7_run : box27696_11_gram1_right.bind (run row27696Orientation.signs 60 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b1435175ba85a973b8a8b754b784a7b397a39797b6b796a8959875a47571b461849853975376b185ba75baa3b8a8b764b797b695b654b6b7967186b576b17661846472) = box27696_11_gram7_run32 :=
  run_from_eq row27696Orientation.signs 32 28 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b1435175ba85a973b8a8b754b784a7b397a39797b6b796a8959875a47571b461849853975376b185ba75baa3b8a8b764b797b695b654b6b7967186b576b17661846472 box27696_11_gram7_run0_eq (box27696_11_gram7_run32_eq)

def box27696_11_gram7 : Tree 12 := .close 60 0x9075907497537062534154316031403175ba63b973b8b3a8a8b754b7b3a7b38797b6b796a895a39573954395987561849853975376b1435175ba85a973b8a8b754b784a7b397a39797b6b796a8959875a47571b461849853975376b185ba75baa3b8a8b764b797b695b654b6b7967186b576b17661846472
private theorem box27696_11_gram7_checked : box27696_11_gram7.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box27696_11_gram7_run (by decide +kernel)

def box27696_11_gram1 : Tree 12 := .split 5 0x73b842b7b397b79676b2 6 7 (81549813874489) box27696_11_gram2 box27696_11_gram7
theorem box27696_11_gram1_checked : box27696_11_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27696_11_gram1_run box27696_11_gram1_left_eq box27696_11_gram1_right_eq box27696_11_gram2_checked box27696_11_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
