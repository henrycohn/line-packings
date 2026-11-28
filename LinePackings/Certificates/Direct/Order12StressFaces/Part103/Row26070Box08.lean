module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26070_8_start : Option (Grid 12) := box26070_8_startRows.map Grid.ofRows
private theorem box26070_8_start_eq : (some (angleStart row26070Pattern row26070Cuts (207112806300908, 207482242207841))) = box26070_8_start := by decide +kernel

private def box26070_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_start.bind (run row26070Orientation.signs 15 0x9571327182302130a984a184819397833271954154314380984021303210))).map Grid.toRows)
private def box26070_8_gram0_run0 : Option (Grid 12) := box26070_8_gram0_run0Rows.map Grid.ofRows
private theorem box26070_8_gram0_run0_eq : (box26070_8_start.bind (run row26070Orientation.signs 15 0x9571327182302130a984a184819397833271954154314380984021303210)) = box26070_8_gram0_run0 := by decide +kernel

private theorem box26070_8_gram0_run : box26070_8_start.bind (run row26070Orientation.signs 15 0x9571327182302130a984a184819397833271954154314380984021303210) = box26070_8_gram0_run0 :=
  box26070_8_gram0_run0_eq

private def box26070_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram0_run0 0 0 1 10 (97985782312355) false).map Grid.toRows)
private def box26070_8_gram0_left : Option (Grid 12) := box26070_8_gram0_leftRows.map Grid.ofRows
private theorem box26070_8_gram0_left_eq : splitChild? row26070Orientation.signs box26070_8_gram0_run0 0 0 1 10 (97985782312355) false = box26070_8_gram0_left := by decide +kernel

private def box26070_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram0_run0 0 0 1 10 (97985782312355) true).map Grid.toRows)
private def box26070_8_gram0_right : Option (Grid 12) := box26070_8_gram0_rightRows.map Grid.ofRows
private theorem box26070_8_gram0_right_eq : splitChild? row26070Orientation.signs box26070_8_gram0_run0 0 0 1 10 (97985782312355) true = box26070_8_gram0_right := by decide +kernel

private def box26070_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram0_left.bind (run row26070Orientation.signs 3 0xa39595a1a041))).map Grid.toRows)
private def box26070_8_gram1_run0 : Option (Grid 12) := box26070_8_gram1_run0Rows.map Grid.ofRows
private theorem box26070_8_gram1_run0_eq : (box26070_8_gram0_left.bind (run row26070Orientation.signs 3 0xa39595a1a041)) = box26070_8_gram1_run0 := by decide +kernel

private theorem box26070_8_gram1_run : box26070_8_gram0_left.bind (run row26070Orientation.signs 3 0xa39595a1a041) = box26070_8_gram1_run0 :=
  box26070_8_gram1_run0_eq

private def box26070_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram1_run0 0 0 3 10 (-86622650374297) false).map Grid.toRows)
private def box26070_8_gram1_left : Option (Grid 12) := box26070_8_gram1_leftRows.map Grid.ofRows
private theorem box26070_8_gram1_left_eq : splitChild? row26070Orientation.signs box26070_8_gram1_run0 0 0 3 10 (-86622650374297) false = box26070_8_gram1_left := by decide +kernel

private def box26070_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram1_run0 0 0 3 10 (-86622650374297) true).map Grid.toRows)
private def box26070_8_gram1_right : Option (Grid 12) := box26070_8_gram1_rightRows.map Grid.ofRows
private theorem box26070_8_gram1_right_eq : splitChild? row26070Orientation.signs box26070_8_gram1_run0 0 0 3 10 (-86622650374297) true = box26070_8_gram1_right := by decide +kernel

private def box26070_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram1_left.bind (run row26070Orientation.signs 14 0x9084987397a1a94091a7a197a097978387a1a940a197a093a983a073))).map Grid.toRows)
private def box26070_8_gram2_run0 : Option (Grid 12) := box26070_8_gram2_run0Rows.map Grid.ofRows
private theorem box26070_8_gram2_run0_eq : (box26070_8_gram1_left.bind (run row26070Orientation.signs 14 0x9084987397a1a94091a7a197a097978387a1a940a197a093a983a073)) = box26070_8_gram2_run0 := by decide +kernel

private theorem box26070_8_gram2_run : box26070_8_gram1_left.bind (run row26070Orientation.signs 14 0x9084987397a1a94091a7a197a097978387a1a940a197a093a983a073) = box26070_8_gram2_run0 :=
  box26070_8_gram2_run0_eq

def box26070_8_gram2 : Tree 12 := .close 14 0x9084987397a1a94091a7a197a097978387a1a940a197a093a983a073
private theorem box26070_8_gram2_checked : box26070_8_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box26070_8_gram2_run (by decide +kernel)

private def box26070_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram1_right.bind (run row26070Orientation.signs 15 0xa971a94071a891a7a197a9879783a0839873807387a1a197a94087a3a083))).map Grid.toRows)
private def box26070_8_gram3_run0 : Option (Grid 12) := box26070_8_gram3_run0Rows.map Grid.ofRows
private theorem box26070_8_gram3_run0_eq : (box26070_8_gram1_right.bind (run row26070Orientation.signs 15 0xa971a94071a891a7a197a9879783a0839873807387a1a197a94087a3a083)) = box26070_8_gram3_run0 := by decide +kernel

private theorem box26070_8_gram3_run : box26070_8_gram1_right.bind (run row26070Orientation.signs 15 0xa971a94071a891a7a197a9879783a0839873807387a1a197a94087a3a083) = box26070_8_gram3_run0 :=
  box26070_8_gram3_run0_eq

def box26070_8_gram3 : Tree 12 := .close 15 0xa971a94071a891a7a197a9879783a0839873807387a1a197a94087a3a083
private theorem box26070_8_gram3_checked : box26070_8_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box26070_8_gram3_run (by decide +kernel)

def box26070_8_gram1 : Tree 12 := .split 3 0xa39595a1a041 3 10 (-86622650374297) box26070_8_gram2 box26070_8_gram3
private theorem box26070_8_gram1_checked : box26070_8_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_8_gram1_run box26070_8_gram1_left_eq box26070_8_gram1_right_eq box26070_8_gram2_checked box26070_8_gram3_checked

private def box26070_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram0_right.bind (run row26070Orientation.signs 20 0x213032712130321021303210327121303210327121303210327121303210b1a5ba81327121303210))).map Grid.toRows)
private def box26070_8_gram4_run0 : Option (Grid 12) := box26070_8_gram4_run0Rows.map Grid.ofRows
private theorem box26070_8_gram4_run0_eq : (box26070_8_gram0_right.bind (run row26070Orientation.signs 20 0x213032712130321021303210327121303210327121303210327121303210b1a5ba81327121303210)) = box26070_8_gram4_run0 := by decide +kernel

private theorem box26070_8_gram4_run : box26070_8_gram0_right.bind (run row26070Orientation.signs 20 0x213032712130321021303210327121303210327121303210327121303210b1a5ba81327121303210) = box26070_8_gram4_run0 :=
  box26070_8_gram4_run0_eq

private def box26070_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram4_run0 0 0 3 10 (-90975024780639) false).map Grid.toRows)
private def box26070_8_gram4_left : Option (Grid 12) := box26070_8_gram4_leftRows.map Grid.ofRows
private theorem box26070_8_gram4_left_eq : splitChild? row26070Orientation.signs box26070_8_gram4_run0 0 0 3 10 (-90975024780639) false = box26070_8_gram4_left := by decide +kernel

private def box26070_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram4_run0 0 0 3 10 (-90975024780639) true).map Grid.toRows)
private def box26070_8_gram4_right : Option (Grid 12) := box26070_8_gram4_rightRows.map Grid.ofRows
private theorem box26070_8_gram4_right_eq : splitChild? row26070Orientation.signs box26070_8_gram4_run0 0 0 3 10 (-90975024780639) true = box26070_8_gram4_right := by decide +kernel

private def box26070_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram4_left.bind (run row26070Orientation.signs 29 0x54a1a1308193a0739840a395957140515097978354a19840a130a0734051a39595a354a354a14390a1305097a0739571b3a8a39595a391a3a093))).map Grid.toRows)
private def box26070_8_gram5_run0 : Option (Grid 12) := box26070_8_gram5_run0Rows.map Grid.ofRows
private theorem box26070_8_gram5_run0_eq : (box26070_8_gram4_left.bind (run row26070Orientation.signs 29 0x54a1a1308193a0739840a395957140515097978354a19840a130a0734051a39595a354a354a14390a1305097a0739571b3a8a39595a391a3a093)) = box26070_8_gram5_run0 := by decide +kernel

private theorem box26070_8_gram5_run : box26070_8_gram4_left.bind (run row26070Orientation.signs 29 0x54a1a1308193a0739840a395957140515097978354a19840a130a0734051a39595a354a354a14390a1305097a0739571b3a8a39595a391a3a093) = box26070_8_gram5_run0 :=
  box26070_8_gram5_run0_eq

private def box26070_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram5_run0 0 0 3 10 (-119796183766776) false).map Grid.toRows)
private def box26070_8_gram5_left : Option (Grid 12) := box26070_8_gram5_leftRows.map Grid.ofRows
private theorem box26070_8_gram5_left_eq : splitChild? row26070Orientation.signs box26070_8_gram5_run0 0 0 3 10 (-119796183766776) false = box26070_8_gram5_left := by decide +kernel

private def box26070_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram5_run0 0 0 3 10 (-119796183766776) true).map Grid.toRows)
private def box26070_8_gram5_right : Option (Grid 12) := box26070_8_gram5_rightRows.map Grid.ofRows
private theorem box26070_8_gram5_right_eq : splitChild? row26070Orientation.signs box26070_8_gram5_run0 0 0 3 10 (-119796183766776) true = box26070_8_gram5_right := by decide +kernel

private def box26070_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram5_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_8_gram6_run0 : Option (Grid 12) := box26070_8_gram6_run0Rows.map Grid.ofRows
private theorem box26070_8_gram6_run0_eq : (box26070_8_gram5_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_8_gram6_run0 := by decide +kernel

private theorem box26070_8_gram6_run : box26070_8_gram5_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_8_gram6_run0 :=
  box26070_8_gram6_run0_eq

def box26070_8_gram6 : Tree 12 := .close 1 0xa031
private theorem box26070_8_gram6_checked : box26070_8_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box26070_8_gram6_run (by decide +kernel)

private def box26070_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram5_right.bind (run row26070Orientation.signs 32 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b29681939783b781b2814081b971927182719541b72198a084a0a94054a381939783807354a1b781b2814081827198a084a04390a1305210b7a887a395a390a3a0734051))).map Grid.toRows)
private def box26070_8_gram7_run0 : Option (Grid 12) := box26070_8_gram7_run0Rows.map Grid.ofRows
private theorem box26070_8_gram7_run0_eq : (box26070_8_gram5_right.bind (run row26070Orientation.signs 32 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b29681939783b781b2814081b971927182719541b72198a084a0a94054a381939783807354a1b781b2814081827198a084a04390a1305210b7a887a395a390a3a0734051)) = box26070_8_gram7_run0 := by decide +kernel

private def box26070_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram7_run0.bind (run row26070Orientation.signs 32 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b2968193))).map Grid.toRows)
private def box26070_8_gram7_run32 : Option (Grid 12) := box26070_8_gram7_run32Rows.map Grid.ofRows
private theorem box26070_8_gram7_run32_eq : (box26070_8_gram7_run0.bind (run row26070Orientation.signs 32 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b2968193)) = box26070_8_gram7_run32 := by decide +kernel

private def box26070_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram7_run32.bind (run row26070Orientation.signs 22 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a9))).map Grid.toRows)
private def box26070_8_gram7_run64 : Option (Grid 12) := box26070_8_gram7_run64Rows.map Grid.ofRows
private theorem box26070_8_gram7_run64_eq : (box26070_8_gram7_run32.bind (run row26070Orientation.signs 22 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a9)) = box26070_8_gram7_run64 := by decide +kernel

private theorem box26070_8_gram7_run : box26070_8_gram5_right.bind (run row26070Orientation.signs 86 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b29681939783b781b2814081b971927182719541b72198a084a0a94054a381939783807354a1b781b2814081827198a084a04390a1305210b7a887a395a390a3a0734051) = box26070_8_gram7_run64 :=
  run_from_eq row26070Orientation.signs 32 54 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b29681939783b781b2814081b971927182719541b72198a084a0a94054a381939783807354a1b781b2814081827198a084a04390a1305210b7a887a395a390a3a0734051 box26070_8_gram7_run0_eq (run_from_eq row26070Orientation.signs 32 22 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b2968193 box26070_8_gram7_run32_eq (box26070_8_gram7_run64_eq))

def box26070_8_gram7 : Tree 12 := .close 86 0xb295b97552b395b2b382b96282b1b781b281957182715271b721872192a032a0a29082902180a92075a952a932a7a29792b6b296b97582b1b2819571b72192a082a0a290a94075a9a29792b6b296b2814081b97195718271b72184a092a0a290a94075a9a29792b6b29681939783b781b2814081b971927182719541b72198a084a0a94054a381939783807354a1b781b2814081827198a084a04390a1305210b7a887a395a390a3a0734051
private theorem box26070_8_gram7_checked : box26070_8_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box26070_8_gram7_run (by decide +kernel)

def box26070_8_gram5 : Tree 12 := .split 29 0x54a1a1308193a0739840a395957140515097978354a19840a130a0734051a39595a354a354a14390a1305097a0739571b3a8a39595a391a3a093 3 10 (-119796183766776) box26070_8_gram6 box26070_8_gram7
private theorem box26070_8_gram5_checked : box26070_8_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box26070_8_gram5_run box26070_8_gram5_left_eq box26070_8_gram5_right_eq box26070_8_gram6_checked box26070_8_gram7_checked

private def box26070_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram4_right.bind (run row26070Orientation.signs 3 0x2180827187a3))).map Grid.toRows)
private def box26070_8_gram8_run0 : Option (Grid 12) := box26070_8_gram8_run0Rows.map Grid.ofRows
private theorem box26070_8_gram8_run0_eq : (box26070_8_gram4_right.bind (run row26070Orientation.signs 3 0x2180827187a3)) = box26070_8_gram8_run0 := by decide +kernel

private theorem box26070_8_gram8_run : box26070_8_gram4_right.bind (run row26070Orientation.signs 3 0x2180827187a3) = box26070_8_gram8_run0 :=
  box26070_8_gram8_run0_eq

private def box26070_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram8_run0 0 0 1 10 (135319970037575) false).map Grid.toRows)
private def box26070_8_gram8_left : Option (Grid 12) := box26070_8_gram8_leftRows.map Grid.ofRows
private theorem box26070_8_gram8_left_eq : splitChild? row26070Orientation.signs box26070_8_gram8_run0 0 0 1 10 (135319970037575) false = box26070_8_gram8_left := by decide +kernel

private def box26070_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram8_run0 0 0 1 10 (135319970037575) true).map Grid.toRows)
private def box26070_8_gram8_right : Option (Grid 12) := box26070_8_gram8_rightRows.map Grid.ofRows
private theorem box26070_8_gram8_right_eq : splitChild? row26070Orientation.signs box26070_8_gram8_run0 0 0 1 10 (135319970037575) true = box26070_8_gram8_right := by decide +kernel

private def box26070_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram8_left.bind (run row26070Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box26070_8_gram9_run0 : Option (Grid 12) := box26070_8_gram9_run0Rows.map Grid.ofRows
private theorem box26070_8_gram9_run0_eq : (box26070_8_gram8_left.bind (run row26070Orientation.signs 1 0x54a1)) = box26070_8_gram9_run0 := by decide +kernel

private theorem box26070_8_gram9_run : box26070_8_gram8_left.bind (run row26070Orientation.signs 1 0x54a1) = box26070_8_gram9_run0 :=
  box26070_8_gram9_run0_eq

private def box26070_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram9_run0 0 0 3 10 (-57146215821277) false).map Grid.toRows)
private def box26070_8_gram9_left : Option (Grid 12) := box26070_8_gram9_leftRows.map Grid.ofRows
private theorem box26070_8_gram9_left_eq : splitChild? row26070Orientation.signs box26070_8_gram9_run0 0 0 3 10 (-57146215821277) false = box26070_8_gram9_left := by decide +kernel

private def box26070_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram9_run0 0 0 3 10 (-57146215821277) true).map Grid.toRows)
private def box26070_8_gram9_right : Option (Grid 12) := box26070_8_gram9_rightRows.map Grid.ofRows
private theorem box26070_8_gram9_right_eq : splitChild? row26070Orientation.signs box26070_8_gram9_run0 0 0 3 10 (-57146215821277) true = box26070_8_gram9_right := by decide +kernel

private def box26070_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram9_left.bind (run row26070Orientation.signs 5 0x40515210509787a395a3))).map Grid.toRows)
private def box26070_8_gram10_run0 : Option (Grid 12) := box26070_8_gram10_run0Rows.map Grid.ofRows
private theorem box26070_8_gram10_run0_eq : (box26070_8_gram9_left.bind (run row26070Orientation.signs 5 0x40515210509787a395a3)) = box26070_8_gram10_run0 := by decide +kernel

private theorem box26070_8_gram10_run : box26070_8_gram9_left.bind (run row26070Orientation.signs 5 0x40515210509787a395a3) = box26070_8_gram10_run0 :=
  box26070_8_gram10_run0_eq

private def box26070_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram10_run0 0 0 1 10 (116652876174965) false).map Grid.toRows)
private def box26070_8_gram10_left : Option (Grid 12) := box26070_8_gram10_leftRows.map Grid.ofRows
private theorem box26070_8_gram10_left_eq : splitChild? row26070Orientation.signs box26070_8_gram10_run0 0 0 1 10 (116652876174965) false = box26070_8_gram10_left := by decide +kernel

private def box26070_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram10_run0 0 0 1 10 (116652876174965) true).map Grid.toRows)
private def box26070_8_gram10_right : Option (Grid 12) := box26070_8_gram10_rightRows.map Grid.ofRows
private theorem box26070_8_gram10_right_eq : splitChild? row26070Orientation.signs box26070_8_gram10_run0 0 0 1 10 (116652876174965) true = box26070_8_gram10_right := by decide +kernel

private def box26070_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram10_left.bind (run row26070Orientation.signs 10 0x8193a05140519840509740519541218054a18271))).map Grid.toRows)
private def box26070_8_gram11_run0 : Option (Grid 12) := box26070_8_gram11_run0Rows.map Grid.ofRows
private theorem box26070_8_gram11_run0_eq : (box26070_8_gram10_left.bind (run row26070Orientation.signs 10 0x8193a05140519840509740519541218054a18271)) = box26070_8_gram11_run0 := by decide +kernel

private theorem box26070_8_gram11_run : box26070_8_gram10_left.bind (run row26070Orientation.signs 10 0x8193a05140519840509740519541218054a18271) = box26070_8_gram11_run0 :=
  box26070_8_gram11_run0_eq

private def box26070_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram11_run0 0 0 3 10 (-74060620300958) false).map Grid.toRows)
private def box26070_8_gram11_left : Option (Grid 12) := box26070_8_gram11_leftRows.map Grid.ofRows
private theorem box26070_8_gram11_left_eq : splitChild? row26070Orientation.signs box26070_8_gram11_run0 0 0 3 10 (-74060620300958) false = box26070_8_gram11_left := by decide +kernel

private def box26070_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_8_gram11_run0 0 0 3 10 (-74060620300958) true).map Grid.toRows)
private def box26070_8_gram11_right : Option (Grid 12) := box26070_8_gram11_rightRows.map Grid.ofRows
private theorem box26070_8_gram11_right_eq : splitChild? row26070Orientation.signs box26070_8_gram11_run0 0 0 3 10 (-74060620300958) true = box26070_8_gram11_right := by decide +kernel

private def box26070_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram11_left.bind (run row26070Orientation.signs 32 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b97592a1b281a27182719541b7212180b7a8a29792b6b296917385a1ba81b281927182712180b9758193978382719541854191a0a940b7a898a387a390a3a093a073))).map Grid.toRows)
private def box26070_8_gram12_run0 : Option (Grid 12) := box26070_8_gram12_run0Rows.map Grid.ofRows
private theorem box26070_8_gram12_run0_eq : (box26070_8_gram11_left.bind (run row26070Orientation.signs 32 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b97592a1b281a27182719541b7212180b7a8a29792b6b296917385a1ba81b281927182712180b9758193978382719541854191a0a940b7a898a387a390a3a093a073)) = box26070_8_gram12_run0 := by decide +kernel

private def box26070_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram12_run0.bind (run row26070Orientation.signs 23 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b975))).map Grid.toRows)
private def box26070_8_gram12_run32 : Option (Grid 12) := box26070_8_gram12_run32Rows.map Grid.ofRows
private theorem box26070_8_gram12_run32_eq : (box26070_8_gram12_run0.bind (run row26070Orientation.signs 23 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b975)) = box26070_8_gram12_run32 := by decide +kernel

private theorem box26070_8_gram12_run : box26070_8_gram11_left.bind (run row26070Orientation.signs 55 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b97592a1b281a27182719541b7212180b7a8a29792b6b296917385a1ba81b281927182712180b9758193978382719541854191a0a940b7a898a387a390a3a093a073) = box26070_8_gram12_run32 :=
  run_from_eq row26070Orientation.signs 32 23 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b97592a1b281a27182719541b7212180b7a8a29792b6b296917385a1ba81b281927182712180b9758193978382719541854191a0a940b7a898a387a390a3a093a073 box26070_8_gram12_run0_eq (box26070_8_gram12_run32_eq)

def box26070_8_gram12 : Tree 12 := .close 55 0x85b282b152a1b28182718521a290829052a921b895b792b6b296b1a5b975b962ba21b72192a0a29092b6b296b97592a1b281a27182719541b7212180b7a8a29792b6b296917385a1ba81b281927182712180b9758193978382719541854191a0a940b7a898a387a390a3a093a073
private theorem box26070_8_gram12_checked : box26070_8_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box26070_8_gram12_run (by decide +kernel)

private def box26070_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram11_right.bind (run row26070Orientation.signs 3 0x30a1a083a031))).map Grid.toRows)
private def box26070_8_gram13_run0 : Option (Grid 12) := box26070_8_gram13_run0Rows.map Grid.ofRows
private theorem box26070_8_gram13_run0_eq : (box26070_8_gram11_right.bind (run row26070Orientation.signs 3 0x30a1a083a031)) = box26070_8_gram13_run0 := by decide +kernel

private theorem box26070_8_gram13_run : box26070_8_gram11_right.bind (run row26070Orientation.signs 3 0x30a1a083a031) = box26070_8_gram13_run0 :=
  box26070_8_gram13_run0_eq

def box26070_8_gram13 : Tree 12 := .close 3 0x30a1a083a031
private theorem box26070_8_gram13_checked : box26070_8_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box26070_8_gram13_run (by decide +kernel)

def box26070_8_gram11 : Tree 12 := .split 10 0x8193a05140519840509740519541218054a18271 3 10 (-74060620300958) box26070_8_gram12 box26070_8_gram13
private theorem box26070_8_gram11_checked : box26070_8_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box26070_8_gram11_run box26070_8_gram11_left_eq box26070_8_gram11_right_eq box26070_8_gram12_checked box26070_8_gram13_checked

private def box26070_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram10_right.bind (run row26070Orientation.signs 17 0x21b7219792b6b296b781b281b97192712180b7a8b1a591a481939783ba8182719840))).map Grid.toRows)
private def box26070_8_gram14_run0 : Option (Grid 12) := box26070_8_gram14_run0Rows.map Grid.ofRows
private theorem box26070_8_gram14_run0_eq : (box26070_8_gram10_right.bind (run row26070Orientation.signs 17 0x21b7219792b6b296b781b281b97192712180b7a8b1a591a481939783ba8182719840)) = box26070_8_gram14_run0 := by decide +kernel

private theorem box26070_8_gram14_run : box26070_8_gram10_right.bind (run row26070Orientation.signs 17 0x21b7219792b6b296b781b281b97192712180b7a8b1a591a481939783ba8182719840) = box26070_8_gram14_run0 :=
  box26070_8_gram14_run0_eq

def box26070_8_gram14 : Tree 12 := .close 17 0x21b7219792b6b296b781b281b97192712180b7a8b1a591a481939783ba8182719840
private theorem box26070_8_gram14_checked : box26070_8_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box26070_8_gram14_run (by decide +kernel)

def box26070_8_gram10 : Tree 12 := .split 5 0x40515210509787a395a3 1 10 (116652876174965) box26070_8_gram11 box26070_8_gram14
private theorem box26070_8_gram10_checked : box26070_8_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box26070_8_gram10_run box26070_8_gram10_left_eq box26070_8_gram10_right_eq box26070_8_gram11_checked box26070_8_gram14_checked

private def box26070_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram9_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_8_gram15_run0 : Option (Grid 12) := box26070_8_gram15_run0Rows.map Grid.ofRows
private theorem box26070_8_gram15_run0_eq : (box26070_8_gram9_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_8_gram15_run0 := by decide +kernel

private theorem box26070_8_gram15_run : box26070_8_gram9_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_8_gram15_run0 :=
  box26070_8_gram15_run0_eq

def box26070_8_gram15 : Tree 12 := .close 1 0x87a3
private theorem box26070_8_gram15_checked : box26070_8_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box26070_8_gram15_run (by decide +kernel)

def box26070_8_gram9 : Tree 12 := .split 1 0x54a1 3 10 (-57146215821277) box26070_8_gram10 box26070_8_gram15
private theorem box26070_8_gram9_checked : box26070_8_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box26070_8_gram9_run box26070_8_gram9_left_eq box26070_8_gram9_right_eq box26070_8_gram10_checked box26070_8_gram15_checked

private def box26070_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_8_gram8_right.bind (run row26070Orientation.signs 10 0xb296b281b97192718271b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_8_gram16_run0 : Option (Grid 12) := box26070_8_gram16_run0Rows.map Grid.ofRows
private theorem box26070_8_gram16_run0_eq : (box26070_8_gram8_right.bind (run row26070Orientation.signs 10 0xb296b281b97192718271b7a8b1a591a487a1ba81)) = box26070_8_gram16_run0 := by decide +kernel

private theorem box26070_8_gram16_run : box26070_8_gram8_right.bind (run row26070Orientation.signs 10 0xb296b281b97192718271b7a8b1a591a487a1ba81) = box26070_8_gram16_run0 :=
  box26070_8_gram16_run0_eq

def box26070_8_gram16 : Tree 12 := .close 10 0xb296b281b97192718271b7a8b1a591a487a1ba81
private theorem box26070_8_gram16_checked : box26070_8_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box26070_8_gram16_run (by decide +kernel)

def box26070_8_gram8 : Tree 12 := .split 3 0x2180827187a3 1 10 (135319970037575) box26070_8_gram9 box26070_8_gram16
private theorem box26070_8_gram8_checked : box26070_8_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box26070_8_gram8_run box26070_8_gram8_left_eq box26070_8_gram8_right_eq box26070_8_gram9_checked box26070_8_gram16_checked

def box26070_8_gram4 : Tree 12 := .split 20 0x213032712130321021303210327121303210327121303210327121303210b1a5ba81327121303210 3 10 (-90975024780639) box26070_8_gram5 box26070_8_gram8
private theorem box26070_8_gram4_checked : box26070_8_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_8_gram4_run box26070_8_gram4_left_eq box26070_8_gram4_right_eq box26070_8_gram5_checked box26070_8_gram8_checked

def box26070_8_gram0 : Tree 12 := .split 15 0x9571327182302130a984a184819397833271954154314380984021303210 1 10 (97985782312355) box26070_8_gram1 box26070_8_gram4
private theorem box26070_8_gram0_checked : box26070_8_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_8_start = true :=
  Tree.checkToFrom_split_eq box26070_8_gram0_run box26070_8_gram0_left_eq box26070_8_gram0_right_eq box26070_8_gram1_checked box26070_8_gram4_checked

def box26070_8 : CoherenceTree 12 := .box box26070_8_gram0

theorem box26070_8_checked : box26070_8.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26070_8_gram0)
    box26070_8_start_eq box26070_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
