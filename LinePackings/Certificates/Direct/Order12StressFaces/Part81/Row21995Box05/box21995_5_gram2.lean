module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box05.Bounds

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_5_gram2_run : box21995_5_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram1_left

private def box21995_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram1_left 0 0 0 5 (162939057227888) false).map Grid.toRows)
private def box21995_5_gram2_left : Option (Grid 12) := box21995_5_gram2_leftRows.map Grid.ofRows
private theorem box21995_5_gram2_left_eq : splitChild? row21995Orientation.signs box21995_5_gram1_left 0 0 0 5 (162939057227888) false = box21995_5_gram2_left := by decide +kernel

private def box21995_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram1_left 0 0 0 5 (162939057227888) true).map Grid.toRows)
private def box21995_5_gram2_right : Option (Grid 12) := box21995_5_gram2_rightRows.map Grid.ofRows
private theorem box21995_5_gram2_right_eq : splitChild? row21995Orientation.signs box21995_5_gram1_left 0 0 0 5 (162939057227888) true = box21995_5_gram2_right := by decide +kernel

private def box21995_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram2_left.bind (run row21995Orientation.signs 26 0x50212150213032515021215021305320321021535321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_5_gram3_run0 : Option (Grid 12) := box21995_5_gram3_run0Rows.map Grid.ofRows
private theorem box21995_5_gram3_run0_eq : (box21995_5_gram2_left.bind (run row21995Orientation.signs 26 0x50212150213032515021215021305320321021535321502121502130532032105021215021303210502121502130321050212150)) = box21995_5_gram3_run0 := by decide +kernel

private theorem box21995_5_gram3_run : box21995_5_gram2_left.bind (run row21995Orientation.signs 26 0x50212150213032515021215021305320321021535321502121502130532032105021215021303210502121502130321050212150) = box21995_5_gram3_run0 :=
  box21995_5_gram3_run0_eq

def box21995_5_gram3 : Tree 12 := .close 26 0x50212150213032515021215021305320321021535321502121502130532032105021215021303210502121502130321050212150
private theorem box21995_5_gram3_checked : box21995_5_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram3_run (by decide +kernel)

private theorem box21995_5_gram4_run : box21995_5_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram2_right

private def box21995_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram2_right 0 0 1 11 (42361172280489) false).map Grid.toRows)
private def box21995_5_gram4_left : Option (Grid 12) := box21995_5_gram4_leftRows.map Grid.ofRows
private theorem box21995_5_gram4_left_eq : splitChild? row21995Orientation.signs box21995_5_gram2_right 0 0 1 11 (42361172280489) false = box21995_5_gram4_left := by decide +kernel

private def box21995_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram2_right 0 0 1 11 (42361172280489) true).map Grid.toRows)
private def box21995_5_gram4_right : Option (Grid 12) := box21995_5_gram4_rightRows.map Grid.ofRows
private theorem box21995_5_gram4_right_eq : splitChild? row21995Orientation.signs box21995_5_gram2_right 0 0 1 11 (42361172280489) true = box21995_5_gram4_right := by decide +kernel

private def box21995_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram4_left.bind (run row21995Orientation.signs 32 0x43814051a69084b1b4a1548184a7a1b461a484b174b1b4a18451a051a69071ba84a7a1b4a8b1a5b174b1b4a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751))).map Grid.toRows)
private def box21995_5_gram5_run0 : Option (Grid 12) := box21995_5_gram5_run0Rows.map Grid.ofRows
private theorem box21995_5_gram5_run0_eq : (box21995_5_gram4_left.bind (run row21995Orientation.signs 32 0x43814051a69084b1b4a1548184a7a1b461a484b174b1b4a18451a051a69071ba84a7a1b4a8b1a5b174b1b4a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751)) = box21995_5_gram5_run0 := by decide +kernel

private def box21995_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram5_run0.bind (run row21995Orientation.signs 1 0x4381))).map Grid.toRows)
private def box21995_5_gram5_run32 : Option (Grid 12) := box21995_5_gram5_run32Rows.map Grid.ofRows
private theorem box21995_5_gram5_run32_eq : (box21995_5_gram5_run0.bind (run row21995Orientation.signs 1 0x4381)) = box21995_5_gram5_run32 := by decide +kernel

private theorem box21995_5_gram5_run : box21995_5_gram4_left.bind (run row21995Orientation.signs 33 0x43814051a69084b1b4a1548184a7a1b461a484b174b1b4a18451a051a69071ba84a7a1b4a8b1a5b174b1b4a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751) = box21995_5_gram5_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x43814051a69084b1b4a1548184a7a1b461a484b174b1b4a18451a051a69071ba84a7a1b4a8b1a5b174b1b4a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751 box21995_5_gram5_run0_eq (box21995_5_gram5_run32_eq)

private def box21995_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram5_run32 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box21995_5_gram5_left : Option (Grid 12) := box21995_5_gram5_leftRows.map Grid.ofRows
private theorem box21995_5_gram5_left_eq : splitChild? row21995Orientation.signs box21995_5_gram5_run32 0 0 0 5 (184471777903999) false = box21995_5_gram5_left := by decide +kernel

private def box21995_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram5_run32 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box21995_5_gram5_right : Option (Grid 12) := box21995_5_gram5_rightRows.map Grid.ofRows
private theorem box21995_5_gram5_right_eq : splitChild? row21995Orientation.signs box21995_5_gram5_run32 0 0 0 5 (184471777903999) true = box21995_5_gram5_right := by decide +kernel

private def box21995_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram5_left.bind (run row21995Orientation.signs 7 0xa960a64090a4a094a05140519460))).map Grid.toRows)
private def box21995_5_gram6_run0 : Option (Grid 12) := box21995_5_gram6_run0Rows.map Grid.ofRows
private theorem box21995_5_gram6_run0_eq : (box21995_5_gram5_left.bind (run row21995Orientation.signs 7 0xa960a64090a4a094a05140519460)) = box21995_5_gram6_run0 := by decide +kernel

private theorem box21995_5_gram6_run : box21995_5_gram5_left.bind (run row21995Orientation.signs 7 0xa960a64090a4a094a05140519460) = box21995_5_gram6_run0 :=
  box21995_5_gram6_run0_eq

def box21995_5_gram6 : Tree 12 := .close 7 0xa960a64090a4a094a05140519460
private theorem box21995_5_gram6_checked : box21995_5_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram6_run (by decide +kernel)

private def box21995_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram5_right.bind (run row21995Orientation.signs 23 0xa350a340431040a9a3b890a4a094a064b352a051a64161b094a0b69094603210b6a9b0524351b251b05121505310))).map Grid.toRows)
private def box21995_5_gram7_run0 : Option (Grid 12) := box21995_5_gram7_run0Rows.map Grid.ofRows
private theorem box21995_5_gram7_run0_eq : (box21995_5_gram5_right.bind (run row21995Orientation.signs 23 0xa350a340431040a9a3b890a4a094a064b352a051a64161b094a0b69094603210b6a9b0524351b251b05121505310)) = box21995_5_gram7_run0 := by decide +kernel

private theorem box21995_5_gram7_run : box21995_5_gram5_right.bind (run row21995Orientation.signs 23 0xa350a340431040a9a3b890a4a094a064b352a051a64161b094a0b69094603210b6a9b0524351b251b05121505310) = box21995_5_gram7_run0 :=
  box21995_5_gram7_run0_eq

def box21995_5_gram7 : Tree 12 := .close 23 0xa350a340431040a9a3b890a4a094a064b352a051a64161b094a0b69094603210b6a9b0524351b251b05121505310
private theorem box21995_5_gram7_checked : box21995_5_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram7_run (by decide +kernel)

def box21995_5_gram5 : Tree 12 := .split 33 0x43814051a69084b1b4a1548184a7a1b461a484b174b1b4a18451a051a69071ba84a7a1b4a8b1a5b174b1b4a1b781a051a541a1b8a8b7a1b581b571b554b1b781b751 0 5 (184471777903999) box21995_5_gram6 box21995_5_gram7
private theorem box21995_5_gram5_checked : box21995_5_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram5_run box21995_5_gram5_left_eq box21995_5_gram5_right_eq box21995_5_gram6_checked box21995_5_gram7_checked

private theorem box21995_5_gram8_run : box21995_5_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram4_right

private def box21995_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram4_right 0 0 0 5 (184471777903999) false).map Grid.toRows)
private def box21995_5_gram8_left : Option (Grid 12) := box21995_5_gram8_leftRows.map Grid.ofRows
private theorem box21995_5_gram8_left_eq : splitChild? row21995Orientation.signs box21995_5_gram4_right 0 0 0 5 (184471777903999) false = box21995_5_gram8_left := by decide +kernel

private def box21995_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram4_right 0 0 0 5 (184471777903999) true).map Grid.toRows)
private def box21995_5_gram8_right : Option (Grid 12) := box21995_5_gram8_rightRows.map Grid.ofRows
private theorem box21995_5_gram8_right_eq : splitChild? row21995Orientation.signs box21995_5_gram4_right 0 0 0 5 (184471777903999) true = box21995_5_gram8_right := by decide +kernel

private def box21995_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram8_left.bind (run row21995Orientation.signs 32 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1b781b49094603210a1b8a8b77385715321537532b7814051213032107385a1b47153753254b1b751b490b460213071203210738570537032b051325021505310))).map Grid.toRows)
private def box21995_5_gram9_run0 : Option (Grid 12) := box21995_5_gram9_run0Rows.map Grid.ofRows
private theorem box21995_5_gram9_run0_eq : (box21995_5_gram8_left.bind (run row21995Orientation.signs 32 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1b781b49094603210a1b8a8b77385715321537532b7814051213032107385a1b47153753254b1b751b490b460213071203210738570537032b051325021505310)) = box21995_5_gram9_run0 := by decide +kernel

private def box21995_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram9_run0.bind (run row21995Orientation.signs 32 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1))).map Grid.toRows)
private def box21995_5_gram9_run32 : Option (Grid 12) := box21995_5_gram9_run32Rows.map Grid.ofRows
private theorem box21995_5_gram9_run32_eq : (box21995_5_gram9_run0.bind (run row21995Orientation.signs 32 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1)) = box21995_5_gram9_run32 := by decide +kernel

private def box21995_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram9_run32.bind (run row21995Orientation.signs 32 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b4909460))).map Grid.toRows)
private def box21995_5_gram9_run64 : Option (Grid 12) := box21995_5_gram9_run64Rows.map Grid.ofRows
private theorem box21995_5_gram9_run64_eq : (box21995_5_gram9_run32.bind (run row21995Orientation.signs 32 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b4909460)) = box21995_5_gram9_run64 := by decide +kernel

private def box21995_5_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram9_run64.bind (run row21995Orientation.signs 9 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7))).map Grid.toRows)
private def box21995_5_gram9_run96 : Option (Grid 12) := box21995_5_gram9_run96Rows.map Grid.ofRows
private theorem box21995_5_gram9_run96_eq : (box21995_5_gram9_run64.bind (run row21995Orientation.signs 9 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7)) = box21995_5_gram9_run96 := by decide +kernel

private theorem box21995_5_gram9_run : box21995_5_gram8_left.bind (run row21995Orientation.signs 105 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1b781b49094603210a1b8a8b77385715321537532b7814051213032107385a1b47153753254b1b751b490b460213071203210738570537032b051325021505310) = box21995_5_gram9_run96 :=
  run_from_eq row21995Orientation.signs 32 73 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1b781b49094603210a1b8a8b77385715321537532b7814051213032107385a1b47153753254b1b751b490b460213071203210738570537032b051325021505310 box21995_5_gram9_run0_eq (run_from_eq row21995Orientation.signs 32 41 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1 box21995_5_gram9_run32_eq (run_from_eq row21995Orientation.signs 32 9 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b4909460 box21995_5_gram9_run64_eq (box21995_5_gram9_run96_eq)))

private def box21995_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram9_run96 0 0 0 5 (173705417565943) false).map Grid.toRows)
private def box21995_5_gram9_left : Option (Grid 12) := box21995_5_gram9_leftRows.map Grid.ofRows
private theorem box21995_5_gram9_left_eq : splitChild? row21995Orientation.signs box21995_5_gram9_run96 0 0 0 5 (173705417565943) false = box21995_5_gram9_left := by decide +kernel

private def box21995_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram9_run96 0 0 0 5 (173705417565943) true).map Grid.toRows)
private def box21995_5_gram9_right : Option (Grid 12) := box21995_5_gram9_rightRows.map Grid.ofRows
private theorem box21995_5_gram9_right_eq : splitChild? row21995Orientation.signs box21995_5_gram9_run96 0 0 0 5 (173705417565943) true = box21995_5_gram9_right := by decide +kernel

private def box21995_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram9_left.bind (run row21995Orientation.signs 6 0xb06440b1b4818451b051b690))).map Grid.toRows)
private def box21995_5_gram10_run0 : Option (Grid 12) := box21995_5_gram10_run0Rows.map Grid.ofRows
private theorem box21995_5_gram10_run0_eq : (box21995_5_gram9_left.bind (run row21995Orientation.signs 6 0xb06440b1b4818451b051b690)) = box21995_5_gram10_run0 := by decide +kernel

private theorem box21995_5_gram10_run : box21995_5_gram9_left.bind (run row21995Orientation.signs 6 0xb06440b1b4818451b051b690) = box21995_5_gram10_run0 :=
  box21995_5_gram10_run0_eq

def box21995_5_gram10 : Tree 12 := .close 6 0xb06440b1b4818451b051b690
private theorem box21995_5_gram10_checked : box21995_5_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram10_run (by decide +kernel)

private def box21995_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram9_right.bind (run row21995Orientation.signs 6 0xb06440b1b4818451b051b690))).map Grid.toRows)
private def box21995_5_gram11_run0 : Option (Grid 12) := box21995_5_gram11_run0Rows.map Grid.ofRows
private theorem box21995_5_gram11_run0_eq : (box21995_5_gram9_right.bind (run row21995Orientation.signs 6 0xb06440b1b4818451b051b690)) = box21995_5_gram11_run0 := by decide +kernel

private theorem box21995_5_gram11_run : box21995_5_gram9_right.bind (run row21995Orientation.signs 6 0xb06440b1b4818451b051b690) = box21995_5_gram11_run0 :=
  box21995_5_gram11_run0_eq

def box21995_5_gram11 : Tree 12 := .close 6 0xb06440b1b4818451b051b690
private theorem box21995_5_gram11_checked : box21995_5_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram11_run (by decide +kernel)

def box21995_5_gram9 : Tree 12 := .split 105 0x84bab1a4a8b154b1b4a1b4909460a1b8a8b7a1b4b1a4b781b0514051b4909460a1b8b1a471a474b154b1b4a14051b4909460a1b454b1b4a14051b49094607120a1b8a8b7a1b454b1b4a1b7814051b49094602130a1b47153215354b1b4a140513210a1b8a8b77385a1b4753254b1b4a1b781b4909460a1b47153b4a1405121303210a1b8a8b77385a1b42153753254b1b4a1b781b49094603210a1b8a8b77385715321537532b7814051213032107385a1b47153753254b1b751b490b460213071203210738570537032b051325021505310 0 5 (173705417565943) box21995_5_gram10 box21995_5_gram11
private theorem box21995_5_gram9_checked : box21995_5_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram9_run box21995_5_gram9_left_eq box21995_5_gram9_right_eq box21995_5_gram10_checked box21995_5_gram11_checked

private def box21995_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram8_right.bind (run row21995Orientation.signs 8 0x8253b490321073852153b05121505310))).map Grid.toRows)
private def box21995_5_gram12_run0 : Option (Grid 12) := box21995_5_gram12_run0Rows.map Grid.ofRows
private theorem box21995_5_gram12_run0_eq : (box21995_5_gram8_right.bind (run row21995Orientation.signs 8 0x8253b490321073852153b05121505310)) = box21995_5_gram12_run0 := by decide +kernel

private theorem box21995_5_gram12_run : box21995_5_gram8_right.bind (run row21995Orientation.signs 8 0x8253b490321073852153b05121505310) = box21995_5_gram12_run0 :=
  box21995_5_gram12_run0_eq

private def box21995_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram12_run0 0 0 1 11 (54049981301890) false).map Grid.toRows)
private def box21995_5_gram12_left : Option (Grid 12) := box21995_5_gram12_leftRows.map Grid.ofRows
private theorem box21995_5_gram12_left_eq : splitChild? row21995Orientation.signs box21995_5_gram12_run0 0 0 1 11 (54049981301890) false = box21995_5_gram12_left := by decide +kernel

private def box21995_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram12_run0 0 0 1 11 (54049981301890) true).map Grid.toRows)
private def box21995_5_gram12_right : Option (Grid 12) := box21995_5_gram12_rightRows.map Grid.ofRows
private theorem box21995_5_gram12_right_eq : splitChild? row21995Orientation.signs box21995_5_gram12_run0 0 0 1 11 (54049981301890) true = box21995_5_gram12_right := by decide +kernel

private def box21995_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram12_left.bind (run row21995Orientation.signs 24 0xb4818451b490946084baa8b140b1b4a1b460a1b8a8b7a1b454b1b4a1b781b690b490a1b8a8b771b5a1b4b781b751b051))).map Grid.toRows)
private def box21995_5_gram13_run0 : Option (Grid 12) := box21995_5_gram13_run0Rows.map Grid.ofRows
private theorem box21995_5_gram13_run0_eq : (box21995_5_gram12_left.bind (run row21995Orientation.signs 24 0xb4818451b490946084baa8b140b1b4a1b460a1b8a8b7a1b454b1b4a1b781b690b490a1b8a8b771b5a1b4b781b751b051)) = box21995_5_gram13_run0 := by decide +kernel

private theorem box21995_5_gram13_run : box21995_5_gram12_left.bind (run row21995Orientation.signs 24 0xb4818451b490946084baa8b140b1b4a1b460a1b8a8b7a1b454b1b4a1b781b690b490a1b8a8b771b5a1b4b781b751b051) = box21995_5_gram13_run0 :=
  box21995_5_gram13_run0_eq

def box21995_5_gram13 : Tree 12 := .close 24 0xb4818451b490946084baa8b140b1b4a1b460a1b8a8b7a1b454b1b4a1b781b690b490a1b8a8b771b5a1b4b781b751b051
private theorem box21995_5_gram13_checked : box21995_5_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram13_run (by decide +kernel)

private def box21995_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram12_right.bind (run row21995Orientation.signs 6 0xa1b4b460b690b720b251b051))).map Grid.toRows)
private def box21995_5_gram14_run0 : Option (Grid 12) := box21995_5_gram14_run0Rows.map Grid.ofRows
private theorem box21995_5_gram14_run0_eq : (box21995_5_gram12_right.bind (run row21995Orientation.signs 6 0xa1b4b460b690b720b251b051)) = box21995_5_gram14_run0 := by decide +kernel

private theorem box21995_5_gram14_run : box21995_5_gram12_right.bind (run row21995Orientation.signs 6 0xa1b4b460b690b720b251b051) = box21995_5_gram14_run0 :=
  box21995_5_gram14_run0_eq

private def box21995_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram14_run0 0 0 0 5 (195238138242054) false).map Grid.toRows)
private def box21995_5_gram14_left : Option (Grid 12) := box21995_5_gram14_leftRows.map Grid.ofRows
private theorem box21995_5_gram14_left_eq : splitChild? row21995Orientation.signs box21995_5_gram14_run0 0 0 0 5 (195238138242054) false = box21995_5_gram14_left := by decide +kernel

private def box21995_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram14_run0 0 0 0 5 (195238138242054) true).map Grid.toRows)
private def box21995_5_gram14_right : Option (Grid 12) := box21995_5_gram14_rightRows.map Grid.ofRows
private theorem box21995_5_gram14_right_eq : splitChild? row21995Orientation.signs box21995_5_gram14_run0 0 0 0 5 (195238138242054) true = box21995_5_gram14_right := by decide +kernel

private def box21995_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram14_left.bind (run row21995Orientation.signs 9 0xb1a4b460a1b8a8b7b781b6907153b0515310))).map Grid.toRows)
private def box21995_5_gram15_run0 : Option (Grid 12) := box21995_5_gram15_run0Rows.map Grid.ofRows
private theorem box21995_5_gram15_run0_eq : (box21995_5_gram14_left.bind (run row21995Orientation.signs 9 0xb1a4b460a1b8a8b7b781b6907153b0515310)) = box21995_5_gram15_run0 := by decide +kernel

private theorem box21995_5_gram15_run : box21995_5_gram14_left.bind (run row21995Orientation.signs 9 0xb1a4b460a1b8a8b7b781b6907153b0515310) = box21995_5_gram15_run0 :=
  box21995_5_gram15_run0_eq

def box21995_5_gram15 : Tree 12 := .close 9 0xb1a4b460a1b8a8b7b781b6907153b0515310
private theorem box21995_5_gram15_checked : box21995_5_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box21995_5_gram15_run (by decide +kernel)

private def box21995_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram14_right.bind (run row21995Orientation.signs 15 0xb1a4b460a1b8b1a4a8b240b1b4a1b460a1b88253a8b2b251b05121505310))).map Grid.toRows)
private def box21995_5_gram16_run0 : Option (Grid 12) := box21995_5_gram16_run0Rows.map Grid.ofRows
private theorem box21995_5_gram16_run0_eq : (box21995_5_gram14_right.bind (run row21995Orientation.signs 15 0xb1a4b460a1b8b1a4a8b240b1b4a1b460a1b88253a8b2b251b05121505310)) = box21995_5_gram16_run0 := by decide +kernel

private theorem box21995_5_gram16_run : box21995_5_gram14_right.bind (run row21995Orientation.signs 15 0xb1a4b460a1b8b1a4a8b240b1b4a1b460a1b88253a8b2b251b05121505310) = box21995_5_gram16_run0 :=
  box21995_5_gram16_run0_eq

def box21995_5_gram16 : Tree 12 := .close 15 0xb1a4b460a1b8b1a4a8b240b1b4a1b460a1b88253a8b2b251b05121505310
private theorem box21995_5_gram16_checked : box21995_5_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box21995_5_gram16_run (by decide +kernel)

def box21995_5_gram14 : Tree 12 := .split 6 0xa1b4b460b690b720b251b051 0 5 (195238138242054) box21995_5_gram15 box21995_5_gram16
private theorem box21995_5_gram14_checked : box21995_5_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram14_run box21995_5_gram14_left_eq box21995_5_gram14_right_eq box21995_5_gram15_checked box21995_5_gram16_checked

def box21995_5_gram12 : Tree 12 := .split 8 0x8253b490321073852153b05121505310 1 11 (54049981301890) box21995_5_gram13 box21995_5_gram14
private theorem box21995_5_gram12_checked : box21995_5_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram12_run box21995_5_gram12_left_eq box21995_5_gram12_right_eq box21995_5_gram13_checked box21995_5_gram14_checked

def box21995_5_gram8 : Tree 12 := .split 0 0x0 0 5 (184471777903999) box21995_5_gram9 box21995_5_gram12
private theorem box21995_5_gram8_checked : box21995_5_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram8_run box21995_5_gram8_left_eq box21995_5_gram8_right_eq box21995_5_gram9_checked box21995_5_gram12_checked

def box21995_5_gram4 : Tree 12 := .split 0 0x0 1 11 (42361172280489) box21995_5_gram5 box21995_5_gram8
private theorem box21995_5_gram4_checked : box21995_5_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_5_gram4_run box21995_5_gram4_left_eq box21995_5_gram4_right_eq box21995_5_gram5_checked box21995_5_gram8_checked

def box21995_5_gram2 : Tree 12 := .split 0 0x0 0 5 (162939057227888) box21995_5_gram3 box21995_5_gram4
theorem box21995_5_gram2_checked : box21995_5_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_5_gram2_run box21995_5_gram2_left_eq box21995_5_gram2_right_eq box21995_5_gram3_checked box21995_5_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
