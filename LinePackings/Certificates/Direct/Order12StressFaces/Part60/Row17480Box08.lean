module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box17480_8_start : Option (Grid 12) := box17480_8_startRows.map Grid.ofRows
private theorem box17480_8_start_eq : (some (angleStart row17480Pattern row17480Cuts (209329421742506, 209698857649439))) = box17480_8_start := by decide +kernel

private def box17480_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_start.bind (run row17480Orientation.signs 14 0x61524381213084b5b5745174328051b8b5a7427571b4b574a5744253))).map Grid.toRows)
private def box17480_8_gram0_run0 : Option (Grid 12) := box17480_8_gram0_run0Rows.map Grid.ofRows
private theorem box17480_8_gram0_run0_eq : (box17480_8_start.bind (run row17480Orientation.signs 14 0x61524381213084b5b5745174328051b8b5a7427571b4b574a5744253)) = box17480_8_gram0_run0 := by decide +kernel

private theorem box17480_8_gram0_run : box17480_8_start.bind (run row17480Orientation.signs 14 0x61524381213084b5b5745174328051b8b5a7427571b4b574a5744253) = box17480_8_gram0_run0 :=
  box17480_8_gram0_run0_eq

private def box17480_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram0_run0 0 0 2 4 (107505159773258) false).map Grid.toRows)
private def box17480_8_gram0_left : Option (Grid 12) := box17480_8_gram0_leftRows.map Grid.ofRows
private theorem box17480_8_gram0_left_eq : splitChild? row17480Orientation.signs box17480_8_gram0_run0 0 0 2 4 (107505159773258) false = box17480_8_gram0_left := by decide +kernel

private def box17480_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram0_run0 0 0 2 4 (107505159773258) true).map Grid.toRows)
private def box17480_8_gram0_right : Option (Grid 12) := box17480_8_gram0_rightRows.map Grid.ofRows
private theorem box17480_8_gram0_right_eq : splitChild? row17480Orientation.signs box17480_8_gram0_run0 0 0 2 4 (107505159773258) true = box17480_8_gram0_right := by decide +kernel

private theorem box17480_8_gram1_run : box17480_8_gram0_left.bind (run row17480Orientation.signs 0 0x0) = box17480_8_gram0_left :=
  run_from_zero row17480Orientation.signs 0 box17480_8_gram0_left

private def box17480_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram0_left 0 0 2 4 (78442319996847) false).map Grid.toRows)
private def box17480_8_gram1_left : Option (Grid 12) := box17480_8_gram1_leftRows.map Grid.ofRows
private theorem box17480_8_gram1_left_eq : splitChild? row17480Orientation.signs box17480_8_gram0_left 0 0 2 4 (78442319996847) false = box17480_8_gram1_left := by decide +kernel

private def box17480_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram0_left 0 0 2 4 (78442319996847) true).map Grid.toRows)
private def box17480_8_gram1_right : Option (Grid 12) := box17480_8_gram1_rightRows.map Grid.ofRows
private theorem box17480_8_gram1_right_eq : splitChild? row17480Orientation.signs box17480_8_gram0_left 0 0 2 4 (78442319996847) true = box17480_8_gram1_right := by decide +kernel

private def box17480_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram1_left.bind (run row17480Orientation.signs 5 0xba42a2b7a2b4b274b254))).map Grid.toRows)
private def box17480_8_gram2_run0 : Option (Grid 12) := box17480_8_gram2_run0Rows.map Grid.ofRows
private theorem box17480_8_gram2_run0_eq : (box17480_8_gram1_left.bind (run row17480Orientation.signs 5 0xba42a2b7a2b4b274b254)) = box17480_8_gram2_run0 := by decide +kernel

private theorem box17480_8_gram2_run : box17480_8_gram1_left.bind (run row17480Orientation.signs 5 0xba42a2b7a2b4b274b254) = box17480_8_gram2_run0 :=
  box17480_8_gram2_run0_eq

def box17480_8_gram2 : Tree 12 := .close 5 0xba42a2b7a2b4b274b254
private theorem box17480_8_gram2_checked : box17480_8_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_8_gram2_run (by decide +kernel)

private def box17480_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram1_right.bind (run row17480Orientation.signs 32 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b240726142403143213240213092b6b6856175b5746174a0647064715475626042403143213240407676b4b674a674b254764240314321b685b5747652645286427542))).map Grid.toRows)
private def box17480_8_gram3_run0 : Option (Grid 12) := box17480_8_gram3_run0Rows.map Grid.ofRows
private theorem box17480_8_gram3_run0_eq : (box17480_8_gram1_right.bind (run row17480Orientation.signs 32 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b240726142403143213240213092b6b6856175b5746174a0647064715475626042403143213240407676b4b674a674b254764240314321b685b5747652645286427542)) = box17480_8_gram3_run0 := by decide +kernel

private def box17480_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram3_run0.bind (run row17480Orientation.signs 32 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b24072))).map Grid.toRows)
private def box17480_8_gram3_run32 : Option (Grid 12) := box17480_8_gram3_run32Rows.map Grid.ofRows
private theorem box17480_8_gram3_run32_eq : (box17480_8_gram3_run0.bind (run row17480Orientation.signs 32 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b24072)) = box17480_8_gram3_run32 := by decide +kernel

private def box17480_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram3_run32.bind (run row17480Orientation.signs 4 0x2164403143213240))).map Grid.toRows)
private def box17480_8_gram3_run64 : Option (Grid 12) := box17480_8_gram3_run64Rows.map Grid.ofRows
private theorem box17480_8_gram3_run64_eq : (box17480_8_gram3_run32.bind (run row17480Orientation.signs 4 0x2164403143213240)) = box17480_8_gram3_run64 := by decide +kernel

private theorem box17480_8_gram3_run : box17480_8_gram1_right.bind (run row17480Orientation.signs 68 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b240726142403143213240213092b6b6856175b5746174a0647064715475626042403143213240407676b4b674a674b254764240314321b685b5747652645286427542) = box17480_8_gram3_run64 :=
  run_from_eq row17480Orientation.signs 32 36 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b240726142403143213240213092b6b6856175b5746174a0647064715475626042403143213240407676b4b674a674b254764240314321b685b5747652645286427542 box17480_8_gram3_run0_eq (run_from_eq row17480Orientation.signs 32 4 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b24072 box17480_8_gram3_run32_eq (box17480_8_gram3_run64_eq))

private def box17480_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram3_run64 0 0 2 4 (92973739885052) false).map Grid.toRows)
private def box17480_8_gram3_left : Option (Grid 12) := box17480_8_gram3_leftRows.map Grid.ofRows
private theorem box17480_8_gram3_left_eq : splitChild? row17480Orientation.signs box17480_8_gram3_run64 0 0 2 4 (92973739885052) false = box17480_8_gram3_left := by decide +kernel

private def box17480_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram3_run64 0 0 2 4 (92973739885052) true).map Grid.toRows)
private def box17480_8_gram3_right : Option (Grid 12) := box17480_8_gram3_rightRows.map Grid.ofRows
private theorem box17480_8_gram3_right_eq : splitChild? row17480Orientation.signs box17480_8_gram3_run64 0 0 2 4 (92973739885052) true = box17480_8_gram3_right := by decide +kernel

private def box17480_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram3_left.bind (run row17480Orientation.signs 25 0x20baa2b7b0a7a096b076b685a075a6b476b4a5b4b674b574b274b06440726452764275427042604250424031432132402130))).map Grid.toRows)
private def box17480_8_gram4_run0 : Option (Grid 12) := box17480_8_gram4_run0Rows.map Grid.ofRows
private theorem box17480_8_gram4_run0_eq : (box17480_8_gram3_left.bind (run row17480Orientation.signs 25 0x20baa2b7b0a7a096b076b685a075a6b476b4a5b4b674b574b274b06440726452764275427042604250424031432132402130)) = box17480_8_gram4_run0 := by decide +kernel

private theorem box17480_8_gram4_run : box17480_8_gram3_left.bind (run row17480Orientation.signs 25 0x20baa2b7b0a7a096b076b685a075a6b476b4a5b4b674b574b274b06440726452764275427042604250424031432132402130) = box17480_8_gram4_run0 :=
  box17480_8_gram4_run0_eq

def box17480_8_gram4 : Tree 12 := .close 25 0x20baa2b7b0a7a096b076b685a075a6b476b4a5b4b674b574b274b06440726452764275427042604250424031432132402130
private theorem box17480_8_gram4_checked : box17480_8_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box17480_8_gram4_run (by decide +kernel)

private def box17480_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram3_right.bind (run row17480Orientation.signs 32 0x20a770a6a09676a5a075a265a6b46042504240314321a69021303210a2b7b685a075a5b4b574b274b26421644072645276427542704260425042403143213240))).map Grid.toRows)
private def box17480_8_gram5_run0 : Option (Grid 12) := box17480_8_gram5_run0Rows.map Grid.ofRows
private theorem box17480_8_gram5_run0_eq : (box17480_8_gram3_right.bind (run row17480Orientation.signs 32 0x20a770a6a09676a5a075a265a6b46042504240314321a69021303210a2b7b685a075a5b4b574b274b26421644072645276427542704260425042403143213240)) = box17480_8_gram5_run0 := by decide +kernel

private theorem box17480_8_gram5_run : box17480_8_gram3_right.bind (run row17480Orientation.signs 32 0x20a770a6a09676a5a075a265a6b46042504240314321a69021303210a2b7b685a075a5b4b574b274b26421644072645276427542704260425042403143213240) = box17480_8_gram5_run0 :=
  box17480_8_gram5_run0_eq

def box17480_8_gram5 : Tree 12 := .close 32 0x20a770a6a09676a5a075a265a6b46042504240314321a69021303210a2b7b685a075a5b4b574b274b26421644072645276427542704260425042403143213240
private theorem box17480_8_gram5_checked : box17480_8_gram5.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box17480_8_gram5_run (by decide +kernel)

def box17480_8_gram3 : Tree 12 := .split 68 0x2164403143213240213061b991b6b685b574216475626142403143213240213061b991b676b461424031432132402130b685b57461937562634240313240431091b676b491b240726142403143213240213092b6b6856175b5746174a0647064715475626042403143213240407676b4b674a674b254764240314321b685b5747652645286427542 2 4 (92973739885052) box17480_8_gram4 box17480_8_gram5
private theorem box17480_8_gram3_checked : box17480_8_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17480_8_gram3_run box17480_8_gram3_left_eq box17480_8_gram3_right_eq box17480_8_gram4_checked box17480_8_gram5_checked

def box17480_8_gram1 : Tree 12 := .split 0 0x0 2 4 (78442319996847) box17480_8_gram2 box17480_8_gram3
private theorem box17480_8_gram1_checked : box17480_8_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_8_gram1_run box17480_8_gram1_left_eq box17480_8_gram1_right_eq box17480_8_gram2_checked box17480_8_gram3_checked

private def box17480_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram0_right.bind (run row17480Orientation.signs 19 0x3241213043203241403121304320a1b23241403121304320403143203210a2742174b2544031))).map Grid.toRows)
private def box17480_8_gram6_run0 : Option (Grid 12) := box17480_8_gram6_run0Rows.map Grid.ofRows
private theorem box17480_8_gram6_run0_eq : (box17480_8_gram0_right.bind (run row17480Orientation.signs 19 0x3241213043203241403121304320a1b23241403121304320403143203210a2742174b2544031)) = box17480_8_gram6_run0 := by decide +kernel

private theorem box17480_8_gram6_run : box17480_8_gram0_right.bind (run row17480Orientation.signs 19 0x3241213043203241403121304320a1b23241403121304320403143203210a2742174b2544031) = box17480_8_gram6_run0 :=
  box17480_8_gram6_run0_eq

private def box17480_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram6_run0 0 0 2 4 (136567999549669) false).map Grid.toRows)
private def box17480_8_gram6_left : Option (Grid 12) := box17480_8_gram6_leftRows.map Grid.ofRows
private theorem box17480_8_gram6_left_eq : splitChild? row17480Orientation.signs box17480_8_gram6_run0 0 0 2 4 (136567999549669) false = box17480_8_gram6_left := by decide +kernel

private def box17480_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram6_run0 0 0 2 4 (136567999549669) true).map Grid.toRows)
private def box17480_8_gram6_right : Option (Grid 12) := box17480_8_gram6_rightRows.map Grid.ofRows
private theorem box17480_8_gram6_right_eq : splitChild? row17480Orientation.signs box17480_8_gram6_run0 0 0 2 4 (136567999549669) true = box17480_8_gram6_right := by decide +kernel

private def box17480_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram6_left.bind (run row17480Orientation.signs 32 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142504240314320714240314021213043204031432032414031213043206174a652b64276427142324140312130432095b4b65464523241a0414031402194602130))).map Grid.toRows)
private def box17480_8_gram7_run0 : Option (Grid 12) := box17480_8_gram7_run0Rows.map Grid.ofRows
private theorem box17480_8_gram7_run0_eq : (box17480_8_gram6_left.bind (run row17480Orientation.signs 32 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142504240314320714240314021213043204031432032414031213043206174a652b64276427142324140312130432095b4b65464523241a0414031402194602130)) = box17480_8_gram7_run0 := by decide +kernel

private def box17480_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram7_run0.bind (run row17480Orientation.signs 17 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142))).map Grid.toRows)
private def box17480_8_gram7_run32 : Option (Grid 12) := box17480_8_gram7_run32Rows.map Grid.ofRows
private theorem box17480_8_gram7_run32_eq : (box17480_8_gram7_run0.bind (run row17480Orientation.signs 17 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142)) = box17480_8_gram7_run32 := by decide +kernel

private theorem box17480_8_gram7_run : box17480_8_gram6_left.bind (run row17480Orientation.signs 49 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142504240314320714240314021213043204031432032414031213043206174a652b64276427142324140312130432095b4b65464523241a0414031402194602130) = box17480_8_gram7_run32 :=
  run_from_eq row17480Orientation.signs 32 17 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142504240314320714240314021213043204031432032414031213043206174a652b64276427142324140312130432095b4b65464523241a0414031402194602130 box17480_8_gram7_run0_eq (box17480_8_gram7_run32_eq)

private def box17480_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram7_run32 0 0 2 4 (122036579661463) false).map Grid.toRows)
private def box17480_8_gram7_left : Option (Grid 12) := box17480_8_gram7_leftRows.map Grid.ofRows
private theorem box17480_8_gram7_left_eq : splitChild? row17480Orientation.signs box17480_8_gram7_run32 0 0 2 4 (122036579661463) false = box17480_8_gram7_left := by decide +kernel

private def box17480_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_8_gram7_run32 0 0 2 4 (122036579661463) true).map Grid.toRows)
private def box17480_8_gram7_right : Option (Grid 12) := box17480_8_gram7_rightRows.map Grid.ofRows
private theorem box17480_8_gram7_right_eq : splitChild? row17480Orientation.signs box17480_8_gram7_run32 0 0 2 4 (122036579661463) true = box17480_8_gram7_right := by decide +kernel

private def box17480_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram7_left.bind (run row17480Orientation.signs 32 0x97a4976294626452764294324261923143212130321061b992b691b6b1a4a1742164b64271426142b6902130321061b991b6b1a4b674a1742164b654b254b0546452764271426042504240314321402121303210))).map Grid.toRows)
private def box17480_8_gram8_run0 : Option (Grid 12) := box17480_8_gram8_run0Rows.map Grid.ofRows
private theorem box17480_8_gram8_run0_eq : (box17480_8_gram7_left.bind (run row17480Orientation.signs 32 0x97a4976294626452764294324261923143212130321061b992b691b6b1a4a1742164b64271426142b6902130321061b991b6b1a4b674a1742164b654b254b0546452764271426042504240314321402121303210)) = box17480_8_gram8_run0 := by decide +kernel

private def box17480_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram8_run0.bind (run row17480Orientation.signs 10 0x97a4976294626452764294324261923143212130))).map Grid.toRows)
private def box17480_8_gram8_run32 : Option (Grid 12) := box17480_8_gram8_run32Rows.map Grid.ofRows
private theorem box17480_8_gram8_run32_eq : (box17480_8_gram8_run0.bind (run row17480Orientation.signs 10 0x97a4976294626452764294324261923143212130)) = box17480_8_gram8_run32 := by decide +kernel

private theorem box17480_8_gram8_run : box17480_8_gram7_left.bind (run row17480Orientation.signs 42 0x97a4976294626452764294324261923143212130321061b992b691b6b1a4a1742164b64271426142b6902130321061b991b6b1a4b674a1742164b654b254b0546452764271426042504240314321402121303210) = box17480_8_gram8_run32 :=
  run_from_eq row17480Orientation.signs 32 10 0x97a4976294626452764294324261923143212130321061b992b691b6b1a4a1742164b64271426142b6902130321061b991b6b1a4b674a1742164b654b254b0546452764271426042504240314321402121303210 box17480_8_gram8_run0_eq (box17480_8_gram8_run32_eq)

def box17480_8_gram8 : Tree 12 := .close 42 0x97a4976294626452764294324261923143212130321061b992b691b6b1a4a1742164b64271426142b6902130321061b991b6b1a4b674a1742164b654b254b0546452764271426042504240314321402121303210
private theorem box17480_8_gram8_checked : box17480_8_gram8.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box17480_8_gram8_run (by decide +kernel)

private def box17480_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram7_right.bind (run row17480Orientation.signs 14 0xa210a096a095a5b4a674a17464527642714260424021956021303210))).map Grid.toRows)
private def box17480_8_gram9_run0 : Option (Grid 12) := box17480_8_gram9_run0Rows.map Grid.ofRows
private theorem box17480_8_gram9_run0_eq : (box17480_8_gram7_right.bind (run row17480Orientation.signs 14 0xa210a096a095a5b4a674a17464527642714260424021956021303210)) = box17480_8_gram9_run0 := by decide +kernel

private theorem box17480_8_gram9_run : box17480_8_gram7_right.bind (run row17480Orientation.signs 14 0xa210a096a095a5b4a674a17464527642714260424021956021303210) = box17480_8_gram9_run0 :=
  box17480_8_gram9_run0_eq

def box17480_8_gram9 : Tree 12 := .close 14 0xa210a096a095a5b4a674a17464527642714260424021956021303210
private theorem box17480_8_gram9_checked : box17480_8_gram9.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box17480_8_gram9_run (by decide +kernel)

def box17480_8_gram7 : Tree 12 := .split 49 0x216461b991a4a1747142946021303210402121303210216461b991a4a17494606142504240314320714240314021213043204031432032414031213043206174a652b64276427142324140312130432095b4b65464523241a0414031402194602130 2 4 (122036579661463) box17480_8_gram8 box17480_8_gram9
private theorem box17480_8_gram7_checked : box17480_8_gram7.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box17480_8_gram7_run box17480_8_gram7_left_eq box17480_8_gram7_right_eq box17480_8_gram8_checked box17480_8_gram9_checked

private def box17480_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_8_gram6_right.bind (run row17480Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17480_8_gram10_run0 : Option (Grid 12) := box17480_8_gram10_run0Rows.map Grid.ofRows
private theorem box17480_8_gram10_run0_eq : (box17480_8_gram6_right.bind (run row17480Orientation.signs 1 0x7042)) = box17480_8_gram10_run0 := by decide +kernel

private theorem box17480_8_gram10_run : box17480_8_gram6_right.bind (run row17480Orientation.signs 1 0x7042) = box17480_8_gram10_run0 :=
  box17480_8_gram10_run0_eq

def box17480_8_gram10 : Tree 12 := .close 1 0x7042
private theorem box17480_8_gram10_checked : box17480_8_gram10.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box17480_8_gram10_run (by decide +kernel)

def box17480_8_gram6 : Tree 12 := .split 19 0x3241213043203241403121304320a1b23241403121304320403143203210a2742174b2544031 2 4 (136567999549669) box17480_8_gram7 box17480_8_gram10
private theorem box17480_8_gram6_checked : box17480_8_gram6.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17480_8_gram6_run box17480_8_gram6_left_eq box17480_8_gram6_right_eq box17480_8_gram7_checked box17480_8_gram10_checked

def box17480_8_gram0 : Tree 12 := .split 14 0x61524381213084b5b5745174328051b8b5a7427571b4b574a5744253 2 4 (107505159773258) box17480_8_gram1 box17480_8_gram6
private theorem box17480_8_gram0_checked : box17480_8_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_8_start = true :=
  Tree.checkToFrom_split_eq box17480_8_gram0_run box17480_8_gram0_left_eq box17480_8_gram0_right_eq box17480_8_gram1_checked box17480_8_gram6_checked

def box17480_8 : CoherenceTree 12 := .box box17480_8_gram0

theorem box17480_8_checked : box17480_8.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17480_8_gram0)
    box17480_8_start_eq box17480_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
