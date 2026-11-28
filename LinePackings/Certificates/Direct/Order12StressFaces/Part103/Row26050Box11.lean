module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box26050_11_start : Option (Grid 12) := box26050_11_startRows.map Grid.ofRows
private theorem box26050_11_start_eq : (some (angleStart row26050Pattern row26050Cuts (207851678114774, 208221114021707))) = box26050_11_start := by decide +kernel

private def box26050_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_start.bind (run row26050Orientation.signs 15 0x32712130321032712130321032712130321054a3a093a853b47132712130))).map Grid.toRows)
private def box26050_11_gram0_run0 : Option (Grid 12) := box26050_11_gram0_run0Rows.map Grid.ofRows
private theorem box26050_11_gram0_run0_eq : (box26050_11_start.bind (run row26050Orientation.signs 15 0x32712130321032712130321032712130321054a3a093a853b47132712130)) = box26050_11_gram0_run0 := by decide +kernel

private theorem box26050_11_gram0_run : box26050_11_start.bind (run row26050Orientation.signs 15 0x32712130321032712130321032712130321054a3a093a853b47132712130) = box26050_11_gram0_run0 :=
  box26050_11_gram0_run0_eq

private def box26050_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram0_run0 0 0 3 6 (-116858542213403) false).map Grid.toRows)
private def box26050_11_gram0_left : Option (Grid 12) := box26050_11_gram0_leftRows.map Grid.ofRows
private theorem box26050_11_gram0_left_eq : splitChild? row26050Orientation.signs box26050_11_gram0_run0 0 0 3 6 (-116858542213403) false = box26050_11_gram0_left := by decide +kernel

private def box26050_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram0_run0 0 0 3 6 (-116858542213403) true).map Grid.toRows)
private def box26050_11_gram0_right : Option (Grid 12) := box26050_11_gram0_rightRows.map Grid.ofRows
private theorem box26050_11_gram0_right_eq : splitChild? row26050Orientation.signs box26050_11_gram0_run0 0 0 3 6 (-116858542213403) true = box26050_11_gram0_right := by decide +kernel

private def box26050_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram0_left.bind (run row26050Orientation.signs 11 0x76316197719691866193978376836173872121303210))).map Grid.toRows)
private def box26050_11_gram1_run0 : Option (Grid 12) := box26050_11_gram1_run0Rows.map Grid.ofRows
private theorem box26050_11_gram1_run0_eq : (box26050_11_gram0_left.bind (run row26050Orientation.signs 11 0x76316197719691866193978376836173872121303210)) = box26050_11_gram1_run0 := by decide +kernel

private theorem box26050_11_gram1_run : box26050_11_gram0_left.bind (run row26050Orientation.signs 11 0x76316197719691866193978376836173872121303210) = box26050_11_gram1_run0 :=
  box26050_11_gram1_run0_eq

def box26050_11_gram1 : Tree 12 := .close 11 0x76316197719691866193978376836173872121303210
private theorem box26050_11_gram1_checked : box26050_11_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_11_gram1_run (by decide +kernel)

private def box26050_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram0_right.bind (run row26050Orientation.signs 20 0xa072a194ba3261803210b387a2738073b37287212130321032712130321032712130321060828271))).map Grid.toRows)
private def box26050_11_gram2_run0 : Option (Grid 12) := box26050_11_gram2_run0Rows.map Grid.ofRows
private theorem box26050_11_gram2_run0_eq : (box26050_11_gram0_right.bind (run row26050Orientation.signs 20 0xa072a194ba3261803210b387a2738073b37287212130321032712130321032712130321060828271)) = box26050_11_gram2_run0 := by decide +kernel

private theorem box26050_11_gram2_run : box26050_11_gram0_right.bind (run row26050Orientation.signs 20 0xa072a194ba3261803210b387a2738073b37287212130321032712130321032712130321060828271) = box26050_11_gram2_run0 :=
  box26050_11_gram2_run0_eq

private def box26050_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram2_run0 0 0 0 6 (77878852398134) false).map Grid.toRows)
private def box26050_11_gram2_left : Option (Grid 12) := box26050_11_gram2_leftRows.map Grid.ofRows
private theorem box26050_11_gram2_left_eq : splitChild? row26050Orientation.signs box26050_11_gram2_run0 0 0 0 6 (77878852398134) false = box26050_11_gram2_left := by decide +kernel

private def box26050_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram2_run0 0 0 0 6 (77878852398134) true).map Grid.toRows)
private def box26050_11_gram2_right : Option (Grid 12) := box26050_11_gram2_rightRows.map Grid.ofRows
private theorem box26050_11_gram2_right_eq : splitChild? row26050Orientation.signs box26050_11_gram2_run0 0 0 0 6 (77878852398134) true = box26050_11_gram2_right := by decide +kernel

private def box26050_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram2_left.bind (run row26050Orientation.signs 2 0x96839860))).map Grid.toRows)
private def box26050_11_gram3_run0 : Option (Grid 12) := box26050_11_gram3_run0Rows.map Grid.ofRows
private theorem box26050_11_gram3_run0_eq : (box26050_11_gram2_left.bind (run row26050Orientation.signs 2 0x96839860)) = box26050_11_gram3_run0 := by decide +kernel

private theorem box26050_11_gram3_run : box26050_11_gram2_left.bind (run row26050Orientation.signs 2 0x96839860) = box26050_11_gram3_run0 :=
  box26050_11_gram3_run0_eq

def box26050_11_gram3 : Tree 12 := .close 2 0x96839860
private theorem box26050_11_gram3_checked : box26050_11_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_11_gram3_run (by decide +kernel)

private theorem box26050_11_gram4_run : box26050_11_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_11_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_11_gram2_right

private def box26050_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram2_right 0 0 3 6 (-71177256309251) false).map Grid.toRows)
private def box26050_11_gram4_left : Option (Grid 12) := box26050_11_gram4_leftRows.map Grid.ofRows
private theorem box26050_11_gram4_left_eq : splitChild? row26050Orientation.signs box26050_11_gram2_right 0 0 3 6 (-71177256309251) false = box26050_11_gram4_left := by decide +kernel

private def box26050_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram2_right 0 0 3 6 (-71177256309251) true).map Grid.toRows)
private def box26050_11_gram4_right : Option (Grid 12) := box26050_11_gram4_rightRows.map Grid.ofRows
private theorem box26050_11_gram4_right_eq : splitChild? row26050Orientation.signs box26050_11_gram2_right 0 0 3 6 (-71177256309251) true = box26050_11_gram4_right := by decide +kernel

private def box26050_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram4_left.bind (run row26050Orientation.signs 1 0x6173))).map Grid.toRows)
private def box26050_11_gram5_run0 : Option (Grid 12) := box26050_11_gram5_run0Rows.map Grid.ofRows
private theorem box26050_11_gram5_run0_eq : (box26050_11_gram4_left.bind (run row26050Orientation.signs 1 0x6173)) = box26050_11_gram5_run0 := by decide +kernel

private theorem box26050_11_gram5_run : box26050_11_gram4_left.bind (run row26050Orientation.signs 1 0x6173) = box26050_11_gram5_run0 :=
  box26050_11_gram5_run0_eq

private def box26050_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram5_run0 0 0 0 6 (104070293394652) false).map Grid.toRows)
private def box26050_11_gram5_left : Option (Grid 12) := box26050_11_gram5_leftRows.map Grid.ofRows
private theorem box26050_11_gram5_left_eq : splitChild? row26050Orientation.signs box26050_11_gram5_run0 0 0 0 6 (104070293394652) false = box26050_11_gram5_left := by decide +kernel

private def box26050_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram5_run0 0 0 0 6 (104070293394652) true).map Grid.toRows)
private def box26050_11_gram5_right : Option (Grid 12) := box26050_11_gram5_rightRows.map Grid.ofRows
private theorem box26050_11_gram5_right_eq : splitChild? row26050Orientation.signs box26050_11_gram5_run0 0 0 0 6 (104070293394652) true = box26050_11_gram5_right := by decide +kernel

private def box26050_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram5_left.bind (run row26050Orientation.signs 1 0xa8b7))).map Grid.toRows)
private def box26050_11_gram6_run0 : Option (Grid 12) := box26050_11_gram6_run0Rows.map Grid.ofRows
private theorem box26050_11_gram6_run0_eq : (box26050_11_gram5_left.bind (run row26050Orientation.signs 1 0xa8b7)) = box26050_11_gram6_run0 := by decide +kernel

private theorem box26050_11_gram6_run : box26050_11_gram5_left.bind (run row26050Orientation.signs 1 0xa8b7) = box26050_11_gram6_run0 :=
  box26050_11_gram6_run0_eq

private def box26050_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram6_run0 0 0 3 6 (-94017899261327) false).map Grid.toRows)
private def box26050_11_gram6_left : Option (Grid 12) := box26050_11_gram6_leftRows.map Grid.ofRows
private theorem box26050_11_gram6_left_eq : splitChild? row26050Orientation.signs box26050_11_gram6_run0 0 0 3 6 (-94017899261327) false = box26050_11_gram6_left := by decide +kernel

private def box26050_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram6_run0 0 0 3 6 (-94017899261327) true).map Grid.toRows)
private def box26050_11_gram6_right : Option (Grid 12) := box26050_11_gram6_rightRows.map Grid.ofRows
private theorem box26050_11_gram6_right_eq : splitChild? row26050Orientation.signs box26050_11_gram6_run0 0 0 3 6 (-94017899261327) true = box26050_11_gram6_right := by decide +kernel

private def box26050_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram6_left.bind (run row26050Orientation.signs 25 0x91a4a983a172a281a86121808260a8b7a6979186a194a97481936193a98397837683a6736173807398638763916361807430))).map Grid.toRows)
private def box26050_11_gram7_run0 : Option (Grid 12) := box26050_11_gram7_run0Rows.map Grid.ofRows
private theorem box26050_11_gram7_run0_eq : (box26050_11_gram6_left.bind (run row26050Orientation.signs 25 0x91a4a983a172a281a86121808260a8b7a6979186a194a97481936193a98397837683a6736173807398638763916361807430)) = box26050_11_gram7_run0 := by decide +kernel

private theorem box26050_11_gram7_run : box26050_11_gram6_left.bind (run row26050Orientation.signs 25 0x91a4a983a172a281a86121808260a8b7a6979186a194a97481936193a98397837683a6736173807398638763916361807430) = box26050_11_gram7_run0 :=
  box26050_11_gram7_run0_eq

def box26050_11_gram7 : Tree 12 := .close 25 0x91a4a983a172a281a86121808260a8b7a6979186a194a97481936193a98397837683a6736173807398638763916361807430
private theorem box26050_11_gram7_checked : box26050_11_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box26050_11_gram7_run (by decide +kernel)

private def box26050_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram6_right.bind (run row26050Orientation.signs 32 0x605465a364a354a350a36493a653a6436543a043504354a1a0814361a631649043906130a69764979086a194a98391636581748164814081849061809860a8b7a9746193807398638763))).map Grid.toRows)
private def box26050_11_gram8_run0 : Option (Grid 12) := box26050_11_gram8_run0Rows.map Grid.ofRows
private theorem box26050_11_gram8_run0_eq : (box26050_11_gram6_right.bind (run row26050Orientation.signs 32 0x605465a364a354a350a36493a653a6436543a043504354a1a0814361a631649043906130a69764979086a194a98391636581748164814081849061809860a8b7a9746193807398638763)) = box26050_11_gram8_run0 := by decide +kernel

private def box26050_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram8_run0.bind (run row26050Orientation.signs 5 0x605465a364a354a350a3))).map Grid.toRows)
private def box26050_11_gram8_run32 : Option (Grid 12) := box26050_11_gram8_run32Rows.map Grid.ofRows
private theorem box26050_11_gram8_run32_eq : (box26050_11_gram8_run0.bind (run row26050Orientation.signs 5 0x605465a364a354a350a3)) = box26050_11_gram8_run32 := by decide +kernel

private theorem box26050_11_gram8_run : box26050_11_gram6_right.bind (run row26050Orientation.signs 37 0x605465a364a354a350a36493a653a6436543a043504354a1a0814361a631649043906130a69764979086a194a98391636581748164814081849061809860a8b7a9746193807398638763) = box26050_11_gram8_run32 :=
  run_from_eq row26050Orientation.signs 32 5 0x605465a364a354a350a36493a653a6436543a043504354a1a0814361a631649043906130a69764979086a194a98391636581748164814081849061809860a8b7a9746193807398638763 box26050_11_gram8_run0_eq (box26050_11_gram8_run32_eq)

def box26050_11_gram8 : Tree 12 := .close 37 0x605465a364a354a350a36493a653a6436543a043504354a1a0814361a631649043906130a69764979086a194a98391636581748164814081849061809860a8b7a9746193807398638763
private theorem box26050_11_gram8_checked : box26050_11_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box26050_11_gram8_run (by decide +kernel)

def box26050_11_gram6 : Tree 12 := .split 1 0xa8b7 3 6 (-94017899261327) box26050_11_gram7 box26050_11_gram8
private theorem box26050_11_gram6_checked : box26050_11_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box26050_11_gram6_run box26050_11_gram6_left_eq box26050_11_gram6_right_eq box26050_11_gram7_checked box26050_11_gram8_checked

private def box26050_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram5_right.bind (run row26050Orientation.signs 22 0xa8b7b3879276a2733271872176219280218082603210b9a7a974608221808260983060828062706282616120))).map Grid.toRows)
private def box26050_11_gram9_run0 : Option (Grid 12) := box26050_11_gram9_run0Rows.map Grid.ofRows
private theorem box26050_11_gram9_run0_eq : (box26050_11_gram5_right.bind (run row26050Orientation.signs 22 0xa8b7b3879276a2733271872176219280218082603210b9a7a974608221808260983060828062706282616120)) = box26050_11_gram9_run0 := by decide +kernel

private theorem box26050_11_gram9_run : box26050_11_gram5_right.bind (run row26050Orientation.signs 22 0xa8b7b3879276a2733271872176219280218082603210b9a7a974608221808260983060828062706282616120) = box26050_11_gram9_run0 :=
  box26050_11_gram9_run0_eq

private def box26050_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram9_run0 0 0 3 6 (-94017899261327) false).map Grid.toRows)
private def box26050_11_gram9_left : Option (Grid 12) := box26050_11_gram9_leftRows.map Grid.ofRows
private theorem box26050_11_gram9_left_eq : splitChild? row26050Orientation.signs box26050_11_gram9_run0 0 0 3 6 (-94017899261327) false = box26050_11_gram9_left := by decide +kernel

private def box26050_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_11_gram9_run0 0 0 3 6 (-94017899261327) true).map Grid.toRows)
private def box26050_11_gram9_right : Option (Grid 12) := box26050_11_gram9_rightRows.map Grid.ofRows
private theorem box26050_11_gram9_right_eq : splitChild? row26050Orientation.signs box26050_11_gram9_run0 0 0 3 6 (-94017899261327) true = box26050_11_gram9_right := by decide +kernel

private def box26050_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram9_left.bind (run row26050Orientation.signs 30 0xa084a072a832a2814081a861826184b0b4908490a8b7a697b097b4a5a19481936193b983a98397839083a67361739863876391637063b372ba323260))).map Grid.toRows)
private def box26050_11_gram10_run0 : Option (Grid 12) := box26050_11_gram10_run0Rows.map Grid.ofRows
private theorem box26050_11_gram10_run0_eq : (box26050_11_gram9_left.bind (run row26050Orientation.signs 30 0xa084a072a832a2814081a861826184b0b4908490a8b7a697b097b4a5a19481936193b983a98397839083a67361739863876391637063b372ba323260)) = box26050_11_gram10_run0 := by decide +kernel

private theorem box26050_11_gram10_run : box26050_11_gram9_left.bind (run row26050Orientation.signs 30 0xa084a072a832a2814081a861826184b0b4908490a8b7a697b097b4a5a19481936193b983a98397839083a67361739863876391637063b372ba323260) = box26050_11_gram10_run0 :=
  box26050_11_gram10_run0_eq

def box26050_11_gram10 : Tree 12 := .close 30 0xa084a072a832a2814081a861826184b0b4908490a8b7a697b097b4a5a19481936193b983a98397839083a67361739863876391637063b372ba323260
private theorem box26050_11_gram10_checked : box26050_11_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box26050_11_gram10_run (by decide +kernel)

private def box26050_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram9_right.bind (run row26050Orientation.signs 32 0x21a7a194a983a890a2802180a8b782969276a084a9747163a072ba327481a281a0814081327176218490749092802180a8b7b3878296b376a194619370939783986387639163ba32))).map Grid.toRows)
private def box26050_11_gram11_run0 : Option (Grid 12) := box26050_11_gram11_run0Rows.map Grid.ofRows
private theorem box26050_11_gram11_run0_eq : (box26050_11_gram9_right.bind (run row26050Orientation.signs 32 0x21a7a194a983a890a2802180a8b782969276a084a9747163a072ba327481a281a0814081327176218490749092802180a8b7b3878296b376a194619370939783986387639163ba32)) = box26050_11_gram11_run0 := by decide +kernel

private def box26050_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram11_run0.bind (run row26050Orientation.signs 4 0x21a7a194a983a890))).map Grid.toRows)
private def box26050_11_gram11_run32 : Option (Grid 12) := box26050_11_gram11_run32Rows.map Grid.ofRows
private theorem box26050_11_gram11_run32_eq : (box26050_11_gram11_run0.bind (run row26050Orientation.signs 4 0x21a7a194a983a890)) = box26050_11_gram11_run32 := by decide +kernel

private theorem box26050_11_gram11_run : box26050_11_gram9_right.bind (run row26050Orientation.signs 36 0x21a7a194a983a890a2802180a8b782969276a084a9747163a072ba327481a281a0814081327176218490749092802180a8b7b3878296b376a194619370939783986387639163ba32) = box26050_11_gram11_run32 :=
  run_from_eq row26050Orientation.signs 32 4 0x21a7a194a983a890a2802180a8b782969276a084a9747163a072ba327481a281a0814081327176218490749092802180a8b7b3878296b376a194619370939783986387639163ba32 box26050_11_gram11_run0_eq (box26050_11_gram11_run32_eq)

def box26050_11_gram11 : Tree 12 := .close 36 0x21a7a194a983a890a2802180a8b782969276a084a9747163a072ba327481a281a0814081327176218490749092802180a8b7b3878296b376a194619370939783986387639163ba32
private theorem box26050_11_gram11_checked : box26050_11_gram11.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box26050_11_gram11_run (by decide +kernel)

def box26050_11_gram9 : Tree 12 := .split 22 0xa8b7b3879276a2733271872176219280218082603210b9a7a974608221808260983060828062706282616120 3 6 (-94017899261327) box26050_11_gram10 box26050_11_gram11
private theorem box26050_11_gram9_checked : box26050_11_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_11_gram9_run box26050_11_gram9_left_eq box26050_11_gram9_right_eq box26050_11_gram10_checked box26050_11_gram11_checked

def box26050_11_gram5 : Tree 12 := .split 1 0x6173 0 6 (104070293394652) box26050_11_gram6 box26050_11_gram9
private theorem box26050_11_gram5_checked : box26050_11_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_11_gram5_run box26050_11_gram5_left_eq box26050_11_gram5_right_eq box26050_11_gram6_checked box26050_11_gram9_checked

private def box26050_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_11_gram4_right.bind (run row26050Orientation.signs 31 0xa172a271a280218082969286a184a084819391738073986387637163849092806398a8b78296927697838073986387634081762184909280639861839863))).map Grid.toRows)
private def box26050_11_gram12_run0 : Option (Grid 12) := box26050_11_gram12_run0Rows.map Grid.ofRows
private theorem box26050_11_gram12_run0_eq : (box26050_11_gram4_right.bind (run row26050Orientation.signs 31 0xa172a271a280218082969286a184a084819391738073986387637163849092806398a8b78296927697838073986387634081762184909280639861839863)) = box26050_11_gram12_run0 := by decide +kernel

private theorem box26050_11_gram12_run : box26050_11_gram4_right.bind (run row26050Orientation.signs 31 0xa172a271a280218082969286a184a084819391738073986387637163849092806398a8b78296927697838073986387634081762184909280639861839863) = box26050_11_gram12_run0 :=
  box26050_11_gram12_run0_eq

def box26050_11_gram12 : Tree 12 := .close 31 0xa172a271a280218082969286a184a084819391738073986387637163849092806398a8b78296927697838073986387634081762184909280639861839863
private theorem box26050_11_gram12_checked : box26050_11_gram12.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_11_gram12_run (by decide +kernel)

def box26050_11_gram4 : Tree 12 := .split 0 0x0 3 6 (-71177256309251) box26050_11_gram5 box26050_11_gram12
private theorem box26050_11_gram4_checked : box26050_11_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_11_gram4_run box26050_11_gram4_left_eq box26050_11_gram4_right_eq box26050_11_gram5_checked box26050_11_gram12_checked

def box26050_11_gram2 : Tree 12 := .split 20 0xa072a194ba3261803210b387a2738073b37287212130321032712130321032712130321060828271 0 6 (77878852398134) box26050_11_gram3 box26050_11_gram4
private theorem box26050_11_gram2_checked : box26050_11_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_11_gram2_run box26050_11_gram2_left_eq box26050_11_gram2_right_eq box26050_11_gram3_checked box26050_11_gram4_checked

def box26050_11_gram0 : Tree 12 := .split 15 0x32712130321032712130321032712130321054a3a093a853b47132712130 3 6 (-116858542213403) box26050_11_gram1 box26050_11_gram2
private theorem box26050_11_gram0_checked : box26050_11_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_11_start = true :=
  Tree.checkToFrom_split_eq box26050_11_gram0_run box26050_11_gram0_left_eq box26050_11_gram0_right_eq box26050_11_gram1_checked box26050_11_gram2_checked

def box26050_11 : CoherenceTree 12 := .box box26050_11_gram0

theorem box26050_11_checked : box26050_11.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box26050_11_gram0)
    box26050_11_start_eq box26050_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
