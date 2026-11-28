module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26050_10_start : Option (Grid 12) := box26050_10_startRows.map Grid.ofRows
private theorem box26050_10_start_eq : (some (angleStart row26050Pattern row26050Cuts (207482242207841, 207851678114774))) = box26050_10_start := by decide +kernel

private def box26050_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_start.bind (run row26050Orientation.signs 13 0x32712130321032712130321054a3a093a853b471327143902130))).map Grid.toRows)
private def box26050_10_gram0_run0 : Option (Grid 12) := box26050_10_gram0_run0Rows.map Grid.ofRows
private theorem box26050_10_gram0_run0_eq : (box26050_10_start.bind (run row26050Orientation.signs 13 0x32712130321032712130321054a3a093a853b471327143902130)) = box26050_10_gram0_run0 := by decide +kernel

private theorem box26050_10_gram0_run : box26050_10_start.bind (run row26050Orientation.signs 13 0x32712130321032712130321054a3a093a853b471327143902130) = box26050_10_gram0_run0 :=
  box26050_10_gram0_run0_eq

private def box26050_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram0_run0 0 0 3 6 (-116128698489512) false).map Grid.toRows)
private def box26050_10_gram0_left : Option (Grid 12) := box26050_10_gram0_leftRows.map Grid.ofRows
private theorem box26050_10_gram0_left_eq : splitChild? row26050Orientation.signs box26050_10_gram0_run0 0 0 3 6 (-116128698489512) false = box26050_10_gram0_left := by decide +kernel

private def box26050_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram0_run0 0 0 3 6 (-116128698489512) true).map Grid.toRows)
private def box26050_10_gram0_right : Option (Grid 12) := box26050_10_gram0_rightRows.map Grid.ofRows
private theorem box26050_10_gram0_right_eq : splitChild? row26050Orientation.signs box26050_10_gram0_run0 0 0 3 6 (-116128698489512) true = box26050_10_gram0_right := by decide +kernel

private def box26050_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram0_left.bind (run row26050Orientation.signs 13 0x7163639163716197719691866193978376836173872121303210))).map Grid.toRows)
private def box26050_10_gram1_run0 : Option (Grid 12) := box26050_10_gram1_run0Rows.map Grid.ofRows
private theorem box26050_10_gram1_run0_eq : (box26050_10_gram0_left.bind (run row26050Orientation.signs 13 0x7163639163716197719691866193978376836173872121303210)) = box26050_10_gram1_run0 := by decide +kernel

private theorem box26050_10_gram1_run : box26050_10_gram0_left.bind (run row26050Orientation.signs 13 0x7163639163716197719691866193978376836173872121303210) = box26050_10_gram1_run0 :=
  box26050_10_gram1_run0_eq

def box26050_10_gram1 : Tree 12 := .close 13 0x7163639163716197719691866193978376836173872121303210
private theorem box26050_10_gram1_checked : box26050_10_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_10_gram1_run (by decide +kernel)

private def box26050_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram0_right.bind (run row26050Orientation.signs 26 0xa8b7b9838073ba32872121303210b387a2733271213032103271872121303210a974b082b3728271327121303210327121303210))).map Grid.toRows)
private def box26050_10_gram2_run0 : Option (Grid 12) := box26050_10_gram2_run0Rows.map Grid.ofRows
private theorem box26050_10_gram2_run0_eq : (box26050_10_gram0_right.bind (run row26050Orientation.signs 26 0xa8b7b9838073ba32872121303210b387a2733271213032103271872121303210a974b082b3728271327121303210327121303210)) = box26050_10_gram2_run0 := by decide +kernel

private theorem box26050_10_gram2_run : box26050_10_gram0_right.bind (run row26050Orientation.signs 26 0xa8b7b9838073ba32872121303210b387a2733271213032103271872121303210a974b082b3728271327121303210327121303210) = box26050_10_gram2_run0 :=
  box26050_10_gram2_run0_eq

private def box26050_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram2_run0 0 0 0 6 (77577198730067) false).map Grid.toRows)
private def box26050_10_gram2_left : Option (Grid 12) := box26050_10_gram2_leftRows.map Grid.ofRows
private theorem box26050_10_gram2_left_eq : splitChild? row26050Orientation.signs box26050_10_gram2_run0 0 0 0 6 (77577198730067) false = box26050_10_gram2_left := by decide +kernel

private def box26050_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram2_run0 0 0 0 6 (77577198730067) true).map Grid.toRows)
private def box26050_10_gram2_right : Option (Grid 12) := box26050_10_gram2_rightRows.map Grid.ofRows
private theorem box26050_10_gram2_right_eq : splitChild? row26050Orientation.signs box26050_10_gram2_run0 0 0 0 6 (77577198730067) true = box26050_10_gram2_right := by decide +kernel

private def box26050_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram2_left.bind (run row26050Orientation.signs 2 0x96839860))).map Grid.toRows)
private def box26050_10_gram3_run0 : Option (Grid 12) := box26050_10_gram3_run0Rows.map Grid.ofRows
private theorem box26050_10_gram3_run0_eq : (box26050_10_gram2_left.bind (run row26050Orientation.signs 2 0x96839860)) = box26050_10_gram3_run0 := by decide +kernel

private theorem box26050_10_gram3_run : box26050_10_gram2_left.bind (run row26050Orientation.signs 2 0x96839860) = box26050_10_gram3_run0 :=
  box26050_10_gram3_run0_eq

def box26050_10_gram3 : Tree 12 := .close 2 0x96839860
private theorem box26050_10_gram3_checked : box26050_10_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_10_gram3_run (by decide +kernel)

private theorem box26050_10_gram4_run : box26050_10_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_10_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_10_gram2_right

private def box26050_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram2_right 0 0 3 6 (-70267208676881) false).map Grid.toRows)
private def box26050_10_gram4_left : Option (Grid 12) := box26050_10_gram4_leftRows.map Grid.ofRows
private theorem box26050_10_gram4_left_eq : splitChild? row26050Orientation.signs box26050_10_gram2_right 0 0 3 6 (-70267208676881) false = box26050_10_gram4_left := by decide +kernel

private def box26050_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram2_right 0 0 3 6 (-70267208676881) true).map Grid.toRows)
private def box26050_10_gram4_right : Option (Grid 12) := box26050_10_gram4_rightRows.map Grid.ofRows
private theorem box26050_10_gram4_right_eq : splitChild? row26050Orientation.signs box26050_10_gram2_right 0 0 3 6 (-70267208676881) true = box26050_10_gram4_right := by decide +kernel

private def box26050_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram4_left.bind (run row26050Orientation.signs 2 0xb3769863))).map Grid.toRows)
private def box26050_10_gram5_run0 : Option (Grid 12) := box26050_10_gram5_run0Rows.map Grid.ofRows
private theorem box26050_10_gram5_run0_eq : (box26050_10_gram4_left.bind (run row26050Orientation.signs 2 0xb3769863)) = box26050_10_gram5_run0 := by decide +kernel

private theorem box26050_10_gram5_run : box26050_10_gram4_left.bind (run row26050Orientation.signs 2 0xb3769863) = box26050_10_gram5_run0 :=
  box26050_10_gram5_run0_eq

private def box26050_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram5_run0 0 0 0 6 (104162938662976) false).map Grid.toRows)
private def box26050_10_gram5_left : Option (Grid 12) := box26050_10_gram5_leftRows.map Grid.ofRows
private theorem box26050_10_gram5_left_eq : splitChild? row26050Orientation.signs box26050_10_gram5_run0 0 0 0 6 (104162938662976) false = box26050_10_gram5_left := by decide +kernel

private def box26050_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram5_run0 0 0 0 6 (104162938662976) true).map Grid.toRows)
private def box26050_10_gram5_right : Option (Grid 12) := box26050_10_gram5_rightRows.map Grid.ofRows
private theorem box26050_10_gram5_right_eq : splitChild? row26050Orientation.signs box26050_10_gram5_run0 0 0 0 6 (104162938662976) true = box26050_10_gram5_right := by decide +kernel

private def box26050_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram5_left.bind (run row26050Orientation.signs 32 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a19485938193a98397839173ba329541b490b98098608260a8b7b9a7b097b387a97497839173807387217490b980b9a795a381937093b983a9839783b08298608260))).map Grid.toRows)
private def box26050_10_gram6_run0 : Option (Grid 12) := box26050_10_gram6_run0Rows.map Grid.ofRows
private theorem box26050_10_gram6_run0_eq : (box26050_10_gram5_left.bind (run row26050Orientation.signs 32 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a19485938193a98397839173ba329541b490b98098608260a8b7b9a7b097b387a97497839173807387217490b980b9a795a381937093b983a9839783b08298608260)) = box26050_10_gram6_run0 := by decide +kernel

private def box26050_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram6_run0.bind (run row26050Orientation.signs 32 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a194))).map Grid.toRows)
private def box26050_10_gram6_run32 : Option (Grid 12) := box26050_10_gram6_run32Rows.map Grid.ofRows
private theorem box26050_10_gram6_run32_eq : (box26050_10_gram6_run0.bind (run row26050Orientation.signs 32 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a194)) = box26050_10_gram6_run32 := by decide +kernel

private def box26050_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram6_run32.bind (run row26050Orientation.signs 3 0xa084a0724081))).map Grid.toRows)
private def box26050_10_gram6_run64 : Option (Grid 12) := box26050_10_gram6_run64Rows.map Grid.ofRows
private theorem box26050_10_gram6_run64_eq : (box26050_10_gram6_run32.bind (run row26050Orientation.signs 3 0xa084a0724081)) = box26050_10_gram6_run64 := by decide +kernel

private theorem box26050_10_gram6_run : box26050_10_gram5_left.bind (run row26050Orientation.signs 67 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a19485938193a98397839173ba329541b490b98098608260a8b7b9a7b097b387a97497839173807387217490b980b9a795a381937093b983a9839783b08298608260) = box26050_10_gram6_run64 :=
  run_from_eq row26050Orientation.signs 32 35 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a19485938193a98397839173ba329541b490b98098608260a8b7b9a7b097b387a97497839173807387217490b980b9a795a381937093b983a9839783b08298608260 box26050_10_gram6_run0_eq (run_from_eq row26050Orientation.signs 32 3 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a194 box26050_10_gram6_run32_eq (box26050_10_gram6_run64_eq))

def box26050_10_gram6 : Tree 12 := .close 67 0xa084a0724081a871a27184b0a230a130a194a094a983a072a281408184b0a89084908260a8b7b097b4a5a194a98391738073a853a072ba3254a1a281a081872184b0a8b7a19485938193a98397839173ba329541b490b98098608260a8b7b9a7b097b387a97497839173807387217490b980b9a795a381937093b983a9839783b08298608260
private theorem box26050_10_gram6_checked : box26050_10_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_10_gram6_run (by decide +kernel)

private def box26050_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram5_right.bind (run row26050Orientation.signs 26 0xa8b7b387a974a2739173b0826082ba32327187213210b38721808260743097836082872121808260b9a760828260608280627062))).map Grid.toRows)
private def box26050_10_gram7_run0 : Option (Grid 12) := box26050_10_gram7_run0Rows.map Grid.ofRows
private theorem box26050_10_gram7_run0_eq : (box26050_10_gram5_right.bind (run row26050Orientation.signs 26 0xa8b7b387a974a2739173b0826082ba32327187213210b38721808260743097836082872121808260b9a760828260608280627062)) = box26050_10_gram7_run0 := by decide +kernel

private theorem box26050_10_gram7_run : box26050_10_gram5_right.bind (run row26050Orientation.signs 26 0xa8b7b387a974a2739173b0826082ba32327187213210b38721808260743097836082872121808260b9a760828260608280627062) = box26050_10_gram7_run0 :=
  box26050_10_gram7_run0_eq

private def box26050_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram7_run0 0 0 3 6 (-93197953583197) false).map Grid.toRows)
private def box26050_10_gram7_left : Option (Grid 12) := box26050_10_gram7_leftRows.map Grid.ofRows
private theorem box26050_10_gram7_left_eq : splitChild? row26050Orientation.signs box26050_10_gram7_run0 0 0 3 6 (-93197953583197) false = box26050_10_gram7_left := by decide +kernel

private def box26050_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_10_gram7_run0 0 0 3 6 (-93197953583197) true).map Grid.toRows)
private def box26050_10_gram7_right : Option (Grid 12) := box26050_10_gram7_rightRows.map Grid.ofRows
private theorem box26050_10_gram7_right_eq : splitChild? row26050Orientation.signs box26050_10_gram7_run0 0 0 3 6 (-93197953583197) true = box26050_10_gram7_right := by decide +kernel

private def box26050_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram7_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a86187618261a82184b0b4908490b98071302130a8b7a697b097b4a5a19481936193a983978390836173986387637063ba3232607630))).map Grid.toRows)
private def box26050_10_gram8_run0 : Option (Grid 12) := box26050_10_gram8_run0Rows.map Grid.ofRows
private theorem box26050_10_gram8_run0_eq : (box26050_10_gram7_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a86187618261a82184b0b4908490b98071302130a8b7a697b097b4a5a19481936193a983978390836173986387637063ba3232607630)) = box26050_10_gram8_run0 := by decide +kernel

private theorem box26050_10_gram8_run : box26050_10_gram7_left.bind (run row26050Orientation.signs 32 0xa0848073a072a2814081a86187618261a82184b0b4908490b98071302130a8b7a697b097b4a5a19481936193a983978390836173986387637063ba3232607630) = box26050_10_gram8_run0 :=
  box26050_10_gram8_run0_eq

def box26050_10_gram8 : Tree 12 := .close 32 0xa0848073a072a2814081a86187618261a82184b0b4908490b98071302130a8b7a697b097b4a5a19481936193a983978390836173986387637063ba3232607630
private theorem box26050_10_gram8_checked : box26050_10_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box26050_10_gram8_run (by decide +kernel)

private def box26050_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram7_right.bind (run row26050Orientation.signs 24 0x21a7a194a983a890a2802180a8b782969276a0847163a072ba32a081408184909280a8b7b387a194619398638763ba32))).map Grid.toRows)
private def box26050_10_gram9_run0 : Option (Grid 12) := box26050_10_gram9_run0Rows.map Grid.ofRows
private theorem box26050_10_gram9_run0_eq : (box26050_10_gram7_right.bind (run row26050Orientation.signs 24 0x21a7a194a983a890a2802180a8b782969276a0847163a072ba32a081408184909280a8b7b387a194619398638763ba32)) = box26050_10_gram9_run0 := by decide +kernel

private theorem box26050_10_gram9_run : box26050_10_gram7_right.bind (run row26050Orientation.signs 24 0x21a7a194a983a890a2802180a8b782969276a0847163a072ba32a081408184909280a8b7b387a194619398638763ba32) = box26050_10_gram9_run0 :=
  box26050_10_gram9_run0_eq

def box26050_10_gram9 : Tree 12 := .close 24 0x21a7a194a983a890a2802180a8b782969276a0847163a072ba32a081408184909280a8b7b387a194619398638763ba32
private theorem box26050_10_gram9_checked : box26050_10_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box26050_10_gram9_run (by decide +kernel)

def box26050_10_gram7 : Tree 12 := .split 26 0xa8b7b387a974a2739173b0826082ba32327187213210b38721808260743097836082872121808260b9a760828260608280627062 3 6 (-93197953583197) box26050_10_gram8 box26050_10_gram9
private theorem box26050_10_gram7_checked : box26050_10_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_10_gram7_run box26050_10_gram7_left_eq box26050_10_gram7_right_eq box26050_10_gram8_checked box26050_10_gram9_checked

def box26050_10_gram5 : Tree 12 := .split 2 0xb3769863 0 6 (104162938662976) box26050_10_gram6 box26050_10_gram7
private theorem box26050_10_gram5_checked : box26050_10_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_10_gram5_run box26050_10_gram5_left_eq box26050_10_gram5_right_eq box26050_10_gram6_checked box26050_10_gram7_checked

private def box26050_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_10_gram4_right.bind (run row26050Orientation.signs 24 0x40b8b4a7b097708380738763ba3274818490b98074306398b097b3877093978380739863876340818490b98063989863))).map Grid.toRows)
private def box26050_10_gram10_run0 : Option (Grid 12) := box26050_10_gram10_run0Rows.map Grid.ofRows
private theorem box26050_10_gram10_run0_eq : (box26050_10_gram4_right.bind (run row26050Orientation.signs 24 0x40b8b4a7b097708380738763ba3274818490b98074306398b097b3877093978380739863876340818490b98063989863)) = box26050_10_gram10_run0 := by decide +kernel

private theorem box26050_10_gram10_run : box26050_10_gram4_right.bind (run row26050Orientation.signs 24 0x40b8b4a7b097708380738763ba3274818490b98074306398b097b3877093978380739863876340818490b98063989863) = box26050_10_gram10_run0 :=
  box26050_10_gram10_run0_eq

def box26050_10_gram10 : Tree 12 := .close 24 0x40b8b4a7b097708380738763ba3274818490b98074306398b097b3877093978380739863876340818490b98063989863
private theorem box26050_10_gram10_checked : box26050_10_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_10_gram10_run (by decide +kernel)

def box26050_10_gram4 : Tree 12 := .split 0 0x0 3 6 (-70267208676881) box26050_10_gram5 box26050_10_gram10
private theorem box26050_10_gram4_checked : box26050_10_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_10_gram4_run box26050_10_gram4_left_eq box26050_10_gram4_right_eq box26050_10_gram5_checked box26050_10_gram10_checked

def box26050_10_gram2 : Tree 12 := .split 26 0xa8b7b9838073ba32872121303210b387a2733271213032103271872121303210a974b082b3728271327121303210327121303210 0 6 (77577198730067) box26050_10_gram3 box26050_10_gram4
private theorem box26050_10_gram2_checked : box26050_10_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_10_gram2_run box26050_10_gram2_left_eq box26050_10_gram2_right_eq box26050_10_gram3_checked box26050_10_gram4_checked

def box26050_10_gram0 : Tree 12 := .split 13 0x32712130321032712130321054a3a093a853b471327143902130 3 6 (-116128698489512) box26050_10_gram1 box26050_10_gram2
private theorem box26050_10_gram0_checked : box26050_10_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_10_start = true :=
  Tree.checkToFrom_split_eq box26050_10_gram0_run box26050_10_gram0_left_eq box26050_10_gram0_right_eq box26050_10_gram1_checked box26050_10_gram2_checked

def box26050_10 : CoherenceTree 12 := .box box26050_10_gram0

theorem box26050_10_checked : box26050_10.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26050_10_gram0)
    box26050_10_start_eq box26050_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
