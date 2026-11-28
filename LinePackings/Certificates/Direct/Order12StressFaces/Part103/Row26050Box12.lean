module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26050_12_start : Option (Grid 12) := box26050_12_startRows.map Grid.ofRows
private theorem box26050_12_start_eq : (some (angleStart row26050Pattern row26050Cuts (208221114021707, 208590549928640))) = box26050_12_start := by decide +kernel

private def box26050_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_start.bind (run row26050Orientation.signs 11 0x32712130321054a38493a093a853b471327143902130))).map Grid.toRows)
private def box26050_12_gram0_run0 : Option (Grid 12) := box26050_12_gram0_run0Rows.map Grid.ofRows
private theorem box26050_12_gram0_run0_eq : (box26050_12_start.bind (run row26050Orientation.signs 11 0x32712130321054a38493a093a853b471327143902130)) = box26050_12_gram0_run0 := by decide +kernel

private theorem box26050_12_gram0_run : box26050_12_start.bind (run row26050Orientation.signs 11 0x32712130321054a38493a093a853b471327143902130) = box26050_12_gram0_run0 :=
  box26050_12_gram0_run0_eq

private def box26050_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram0_run0 0 0 3 6 (-117589355706549) false).map Grid.toRows)
private def box26050_12_gram0_left : Option (Grid 12) := box26050_12_gram0_leftRows.map Grid.ofRows
private theorem box26050_12_gram0_left_eq : splitChild? row26050Orientation.signs box26050_12_gram0_run0 0 0 3 6 (-117589355706549) false = box26050_12_gram0_left := by decide +kernel

private def box26050_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram0_run0 0 0 3 6 (-117589355706549) true).map Grid.toRows)
private def box26050_12_gram0_right : Option (Grid 12) := box26050_12_gram0_rightRows.map Grid.ofRows
private theorem box26050_12_gram0_right_eq : splitChild? row26050Orientation.signs box26050_12_gram0_run0 0 0 3 6 (-117589355706549) true = box26050_12_gram0_right := by decide +kernel

private def box26050_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram0_left.bind (run row26050Orientation.signs 11 0x76316197719691866193978376836173872121303210))).map Grid.toRows)
private def box26050_12_gram1_run0 : Option (Grid 12) := box26050_12_gram1_run0Rows.map Grid.ofRows
private theorem box26050_12_gram1_run0_eq : (box26050_12_gram0_left.bind (run row26050Orientation.signs 11 0x76316197719691866193978376836173872121303210)) = box26050_12_gram1_run0 := by decide +kernel

private theorem box26050_12_gram1_run : box26050_12_gram0_left.bind (run row26050Orientation.signs 11 0x76316197719691866193978376836173872121303210) = box26050_12_gram1_run0 :=
  box26050_12_gram1_run0_eq

def box26050_12_gram1 : Tree 12 := .close 11 0x76316197719691866193978376836173872121303210
private theorem box26050_12_gram1_checked : box26050_12_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_12_gram1_run (by decide +kernel)

private def box26050_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram0_right.bind (run row26050Orientation.signs 30 0xa072ba323210b38787212130a194a273b3723271213032108073872121303210b9a7a9747093978332718721743021303210b0828271327121303210))).map Grid.toRows)
private def box26050_12_gram2_run0 : Option (Grid 12) := box26050_12_gram2_run0Rows.map Grid.ofRows
private theorem box26050_12_gram2_run0_eq : (box26050_12_gram0_right.bind (run row26050Orientation.signs 30 0xa072ba323210b38787212130a194a273b3723271213032108073872121303210b9a7a9747093978332718721743021303210b0828271327121303210)) = box26050_12_gram2_run0 := by decide +kernel

private theorem box26050_12_gram2_run : box26050_12_gram0_right.bind (run row26050Orientation.signs 30 0xa072ba323210b38787212130a194a273b3723271213032108073872121303210b9a7a9747093978332718721743021303210b0828271327121303210) = box26050_12_gram2_run0 :=
  box26050_12_gram2_run0_eq

private def box26050_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram2_run0 0 0 0 6 (78174444998829) false).map Grid.toRows)
private def box26050_12_gram2_left : Option (Grid 12) := box26050_12_gram2_leftRows.map Grid.ofRows
private theorem box26050_12_gram2_left_eq : splitChild? row26050Orientation.signs box26050_12_gram2_run0 0 0 0 6 (78174444998829) false = box26050_12_gram2_left := by decide +kernel

private def box26050_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram2_run0 0 0 0 6 (78174444998829) true).map Grid.toRows)
private def box26050_12_gram2_right : Option (Grid 12) := box26050_12_gram2_rightRows.map Grid.ofRows
private theorem box26050_12_gram2_right_eq : splitChild? row26050Orientation.signs box26050_12_gram2_run0 0 0 0 6 (78174444998829) true = box26050_12_gram2_right := by decide +kernel

private def box26050_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram2_left.bind (run row26050Orientation.signs 4 0x9876879076909860))).map Grid.toRows)
private def box26050_12_gram3_run0 : Option (Grid 12) := box26050_12_gram3_run0Rows.map Grid.ofRows
private theorem box26050_12_gram3_run0_eq : (box26050_12_gram2_left.bind (run row26050Orientation.signs 4 0x9876879076909860)) = box26050_12_gram3_run0 := by decide +kernel

private theorem box26050_12_gram3_run : box26050_12_gram2_left.bind (run row26050Orientation.signs 4 0x9876879076909860) = box26050_12_gram3_run0 :=
  box26050_12_gram3_run0_eq

def box26050_12_gram3 : Tree 12 := .close 4 0x9876879076909860
private theorem box26050_12_gram3_checked : box26050_12_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_12_gram3_run (by decide +kernel)

private theorem box26050_12_gram4_run : box26050_12_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_12_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_12_gram2_right

private def box26050_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram2_right 0 0 3 6 (-72088758595504) false).map Grid.toRows)
private def box26050_12_gram4_left : Option (Grid 12) := box26050_12_gram4_leftRows.map Grid.ofRows
private theorem box26050_12_gram4_left_eq : splitChild? row26050Orientation.signs box26050_12_gram2_right 0 0 3 6 (-72088758595504) false = box26050_12_gram4_left := by decide +kernel

private def box26050_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram2_right 0 0 3 6 (-72088758595504) true).map Grid.toRows)
private def box26050_12_gram4_right : Option (Grid 12) := box26050_12_gram4_rightRows.map Grid.ofRows
private theorem box26050_12_gram4_right_eq : splitChild? row26050Orientation.signs box26050_12_gram2_right 0 0 3 6 (-72088758595504) true = box26050_12_gram4_right := by decide +kernel

private def box26050_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram4_left.bind (run row26050Orientation.signs 10 0xb490b980b097b980b097b983ba53b37661739863))).map Grid.toRows)
private def box26050_12_gram5_run0 : Option (Grid 12) := box26050_12_gram5_run0Rows.map Grid.ofRows
private theorem box26050_12_gram5_run0_eq : (box26050_12_gram4_left.bind (run row26050Orientation.signs 10 0xb490b980b097b980b097b983ba53b37661739863)) = box26050_12_gram5_run0 := by decide +kernel

private theorem box26050_12_gram5_run : box26050_12_gram4_left.bind (run row26050Orientation.signs 10 0xb490b980b097b980b097b983ba53b37661739863) = box26050_12_gram5_run0 :=
  box26050_12_gram5_run0_eq

private def box26050_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram5_run0 0 0 0 6 (103967586756014) false).map Grid.toRows)
private def box26050_12_gram5_left : Option (Grid 12) := box26050_12_gram5_leftRows.map Grid.ofRows
private theorem box26050_12_gram5_left_eq : splitChild? row26050Orientation.signs box26050_12_gram5_run0 0 0 0 6 (103967586756014) false = box26050_12_gram5_left := by decide +kernel

private def box26050_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram5_run0 0 0 0 6 (103967586756014) true).map Grid.toRows)
private def box26050_12_gram5_right : Option (Grid 12) := box26050_12_gram5_rightRows.map Grid.ofRows
private theorem box26050_12_gram5_right_eq : splitChild? row26050Orientation.signs box26050_12_gram5_run0 0 0 0 6 (103967586756014) true = box26050_12_gram5_right := by decide +kernel

private def box26050_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram5_left.bind (run row26050Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box26050_12_gram6_run0 : Option (Grid 12) := box26050_12_gram6_run0Rows.map Grid.ofRows
private theorem box26050_12_gram6_run0_eq : (box26050_12_gram5_left.bind (run row26050Orientation.signs 1 0xa8b7)) = box26050_12_gram6_run0 := by decide +kernel

private theorem box26050_12_gram6_run : box26050_12_gram5_left.bind (run row26050Orientation.signs 1 0xa8b7) = box26050_12_gram6_run0 :=
  box26050_12_gram6_run0_eq

private def box26050_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram6_run0 0 0 3 6 (-94839057151027) false).map Grid.toRows)
private def box26050_12_gram6_left : Option (Grid 12) := box26050_12_gram6_leftRows.map Grid.ofRows
private theorem box26050_12_gram6_left_eq : splitChild? row26050Orientation.signs box26050_12_gram6_run0 0 0 3 6 (-94839057151027) false = box26050_12_gram6_left := by decide +kernel

private def box26050_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_12_gram6_run0 0 0 3 6 (-94839057151027) true).map Grid.toRows)
private def box26050_12_gram6_right : Option (Grid 12) := box26050_12_gram6_rightRows.map Grid.ofRows
private theorem box26050_12_gram6_right_eq : splitChild? row26050Orientation.signs box26050_12_gram6_run0 0 0 3 6 (-94839057151027) true = box26050_12_gram6_right := by decide +kernel

private def box26050_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram6_left.bind (run row26050Orientation.signs 22 0x91a4a983a172a281a861826121808260a8b7a6979186a19481936193a98397837683a6736173807398638763))).map Grid.toRows)
private def box26050_12_gram7_run0 : Option (Grid 12) := box26050_12_gram7_run0Rows.map Grid.ofRows
private theorem box26050_12_gram7_run0_eq : (box26050_12_gram6_left.bind (run row26050Orientation.signs 22 0x91a4a983a172a281a861826121808260a8b7a6979186a19481936193a98397837683a6736173807398638763)) = box26050_12_gram7_run0 := by decide +kernel

private theorem box26050_12_gram7_run : box26050_12_gram6_left.bind (run row26050Orientation.signs 22 0x91a4a983a172a281a861826121808260a8b7a6979186a19481936193a98397837683a6736173807398638763) = box26050_12_gram7_run0 :=
  box26050_12_gram7_run0_eq

def box26050_12_gram7 : Tree 12 := .close 22 0x91a4a983a172a281a861826121808260a8b7a6979186a19481936193a98397837683a6736173807398638763
private theorem box26050_12_gram7_checked : box26050_12_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box26050_12_gram7_run (by decide +kernel)

private def box26050_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram6_right.bind (run row26050Orientation.signs 30 0x819691a4a983a172a281a82161802180a8b782969276a19487938193a98391637163ba3232719280618098608260a8b7b38761937683807398638763))).map Grid.toRows)
private def box26050_12_gram8_run0 : Option (Grid 12) := box26050_12_gram8_run0Rows.map Grid.ofRows
private theorem box26050_12_gram8_run0_eq : (box26050_12_gram6_right.bind (run row26050Orientation.signs 30 0x819691a4a983a172a281a82161802180a8b782969276a19487938193a98391637163ba3232719280618098608260a8b7b38761937683807398638763)) = box26050_12_gram8_run0 := by decide +kernel

private theorem box26050_12_gram8_run : box26050_12_gram6_right.bind (run row26050Orientation.signs 30 0x819691a4a983a172a281a82161802180a8b782969276a19487938193a98391637163ba3232719280618098608260a8b7b38761937683807398638763) = box26050_12_gram8_run0 :=
  box26050_12_gram8_run0_eq

def box26050_12_gram8 : Tree 12 := .close 30 0x819691a4a983a172a281a82161802180a8b782969276a19487938193a98391637163ba3232719280618098608260a8b7b38761937683807398638763
private theorem box26050_12_gram8_checked : box26050_12_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box26050_12_gram8_run (by decide +kernel)

def box26050_12_gram6 : Tree 12 := .split 1 0xa8b7 3 6 (-94839057151027) box26050_12_gram7 box26050_12_gram8
private theorem box26050_12_gram6_checked : box26050_12_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box26050_12_gram6_run box26050_12_gram6_left_eq box26050_12_gram6_right_eq box26050_12_gram7_checked box26050_12_gram8_checked

private def box26050_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram5_right.bind (run row26050Orientation.signs 32 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a2739173b0826082ba3232718721b980218082603210b9a7a297b097b387a9749783b082608287218490b98092802180826098307430706360828062706282616120))).map Grid.toRows)
private def box26050_12_gram9_run0 : Option (Grid 12) := box26050_12_gram9_run0Rows.map Grid.ofRows
private theorem box26050_12_gram9_run0_eq : (box26050_12_gram5_right.bind (run row26050Orientation.signs 32 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a2739173b0826082ba3232718721b980218082603210b9a7a297b097b387a9749783b082608287218490b98092802180826098307430706360828062706282616120)) = box26050_12_gram9_run0 := by decide +kernel

private def box26050_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram9_run0.bind (run row26050Orientation.signs 32 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a273))).map Grid.toRows)
private def box26050_12_gram9_run32 : Option (Grid 12) := box26050_12_gram9_run32Rows.map Grid.ofRows
private theorem box26050_12_gram9_run32_eq : (box26050_12_gram9_run0.bind (run row26050Orientation.signs 32 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a273)) = box26050_12_gram9_run32 := by decide +kernel

private def box26050_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram9_run32.bind (run row26050Orientation.signs 31 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a0813271))).map Grid.toRows)
private def box26050_12_gram9_run64 : Option (Grid 12) := box26050_12_gram9_run64Rows.map Grid.ofRows
private theorem box26050_12_gram9_run64_eq : (box26050_12_gram9_run32.bind (run row26050Orientation.signs 31 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a0813271)) = box26050_12_gram9_run64 := by decide +kernel

private theorem box26050_12_gram9_run : box26050_12_gram5_right.bind (run row26050Orientation.signs 95 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a2739173b0826082ba3232718721b980218082603210b9a7a297b097b387a9749783b082608287218490b98092802180826098307430706360828062706282616120) = box26050_12_gram9_run64 :=
  run_from_eq row26050Orientation.signs 32 63 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a2739173b0826082ba3232718721b980218082603210b9a7a297b097b387a9749783b082608287218490b98092802180826098307430706360828062706282616120 box26050_12_gram9_run0_eq (run_from_eq row26050Orientation.signs 32 31 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a273 box26050_12_gram9_run32_eq (box26050_12_gram9_run64_eq))

def box26050_12_gram9 : Tree 12 := .close 95 0xb09550b495a490a450a4a094b08495a3a983a072a2814081a84184b0a890b980b480a180b940a940a8b7b097b4a5a194a983a072ba3254a1a281a08132718721a890b98021808260a194a084a983978391738721a8903210a8b7b9a7a084b0826082a072ba32a08184b0218082603210a8b7b097b387b4a5a1949783a2739173b0826082ba3232718721b980218082603210b9a7a297b097b387a9749783b082608287218490b98092802180826098307430706360828062706282616120
private theorem box26050_12_gram9_checked : box26050_12_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box26050_12_gram9_run (by decide +kernel)

def box26050_12_gram5 : Tree 12 := .split 10 0xb490b980b097b980b097b983ba53b37661739863 0 6 (103967586756014) box26050_12_gram6 box26050_12_gram9
private theorem box26050_12_gram5_checked : box26050_12_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_12_gram5_run box26050_12_gram5_left_eq box26050_12_gram5_right_eq box26050_12_gram6_checked box26050_12_gram9_checked

private def box26050_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram4_right.bind (run row26050Orientation.signs 32 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974819397837483917361738073986387637163ba32748140817621849092806398a8b7b38782969276978376836173807398638763408184909280639861839863))).map Grid.toRows)
private def box26050_12_gram10_run0 : Option (Grid 12) := box26050_12_gram10_run0Rows.map Grid.ofRows
private theorem box26050_12_gram10_run0_eq : (box26050_12_gram4_right.bind (run row26050Orientation.signs 32 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974819397837483917361738073986387637163ba32748140817621849092806398a8b7b38782969276978376836173807398638763408184909280639861839863)) = box26050_12_gram10_run0 := by decide +kernel

private def box26050_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_12_gram10_run0.bind (run row26050Orientation.signs 20 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974))).map Grid.toRows)
private def box26050_12_gram10_run32 : Option (Grid 12) := box26050_12_gram10_run32Rows.map Grid.ofRows
private theorem box26050_12_gram10_run32_eq : (box26050_12_gram10_run0.bind (run row26050Orientation.signs 20 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974)) = box26050_12_gram10_run32 := by decide +kernel

private theorem box26050_12_gram10_run : box26050_12_gram4_right.bind (run row26050Orientation.signs 52 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974819397837483917361738073986387637163ba32748140817621849092806398a8b7b38782969276978376836173807398638763408184909280639861839863) = box26050_12_gram10_run32 :=
  run_from_eq row26050Orientation.signs 32 20 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974819397837483917361738073986387637163ba32748140817621849092806398a8b7b38782969276978376836173807398638763408184909280639861839863 box26050_12_gram10_run0_eq (box26050_12_gram10_run32_eq)

def box26050_12_gram10 : Tree 12 := .close 52 0x706370a260a276a1a081a871a671a271a631a6217621a2802180a8b7a69782969286a184a084a974819397837483917361738073986387637163ba32748140817621849092806398a8b7b38782969276978376836173807398638763408184909280639861839863
private theorem box26050_12_gram10_checked : box26050_12_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_12_gram10_run (by decide +kernel)

def box26050_12_gram4 : Tree 12 := .split 0 0x0 3 6 (-72088758595504) box26050_12_gram5 box26050_12_gram10
private theorem box26050_12_gram4_checked : box26050_12_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_12_gram4_run box26050_12_gram4_left_eq box26050_12_gram4_right_eq box26050_12_gram5_checked box26050_12_gram10_checked

def box26050_12_gram2 : Tree 12 := .split 30 0xa072ba323210b38787212130a194a273b3723271213032108073872121303210b9a7a9747093978332718721743021303210b0828271327121303210 0 6 (78174444998829) box26050_12_gram3 box26050_12_gram4
private theorem box26050_12_gram2_checked : box26050_12_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_12_gram2_run box26050_12_gram2_left_eq box26050_12_gram2_right_eq box26050_12_gram3_checked box26050_12_gram4_checked

def box26050_12_gram0 : Tree 12 := .split 11 0x32712130321054a38493a093a853b471327143902130 3 6 (-117589355706549) box26050_12_gram1 box26050_12_gram2
private theorem box26050_12_gram0_checked : box26050_12_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_12_start = true :=
  Tree.checkToFrom_split_eq box26050_12_gram0_run box26050_12_gram0_left_eq box26050_12_gram0_right_eq box26050_12_gram1_checked box26050_12_gram2_checked

def box26050_12 : CoherenceTree 12 := .box box26050_12_gram0

theorem box26050_12_checked : box26050_12.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26050_12_gram0)
    box26050_12_start_eq box26050_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
