module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box26070_7_start : Option (Grid 12) := box26070_7_startRows.map Grid.ofRows
private theorem box26070_7_start_eq : (some (angleStart row26070Pattern row26070Cuts (206743370393976, 207112806300908))) = box26070_7_start := by decide +kernel

private def box26070_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_start.bind (run row26070Orientation.signs 12 0xa194a9848193957132719541543143809840823021303210))).map Grid.toRows)
private def box26070_7_gram0_run0 : Option (Grid 12) := box26070_7_gram0_run0Rows.map Grid.ofRows
private theorem box26070_7_gram0_run0_eq : (box26070_7_start.bind (run row26070Orientation.signs 12 0xa194a9848193957132719541543143809840823021303210)) = box26070_7_gram0_run0 := by decide +kernel

private theorem box26070_7_gram0_run : box26070_7_start.bind (run row26070Orientation.signs 12 0xa194a9848193957132719541543143809840823021303210) = box26070_7_gram0_run0 :=
  box26070_7_gram0_run0_eq

private def box26070_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram0_run0 0 0 1 10 (97697189059634) false).map Grid.toRows)
private def box26070_7_gram0_left : Option (Grid 12) := box26070_7_gram0_leftRows.map Grid.ofRows
private theorem box26070_7_gram0_left_eq : splitChild? row26070Orientation.signs box26070_7_gram0_run0 0 0 1 10 (97697189059634) false = box26070_7_gram0_left := by decide +kernel

private def box26070_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram0_run0 0 0 1 10 (97697189059634) true).map Grid.toRows)
private def box26070_7_gram0_right : Option (Grid 12) := box26070_7_gram0_rightRows.map Grid.ofRows
private theorem box26070_7_gram0_right_eq : splitChild? row26070Orientation.signs box26070_7_gram0_run0 0 0 1 10 (97697189059634) true = box26070_7_gram0_right := by decide +kernel

private def box26070_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram0_left.bind (run row26070Orientation.signs 4 0xa395954154a1a041))).map Grid.toRows)
private def box26070_7_gram1_run0 : Option (Grid 12) := box26070_7_gram1_run0Rows.map Grid.ofRows
private theorem box26070_7_gram1_run0_eq : (box26070_7_gram0_left.bind (run row26070Orientation.signs 4 0xa395954154a1a041)) = box26070_7_gram1_run0 := by decide +kernel

private theorem box26070_7_gram1_run : box26070_7_gram0_left.bind (run row26070Orientation.signs 4 0xa395954154a1a041) = box26070_7_gram1_run0 :=
  box26070_7_gram1_run0_eq

private def box26070_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram1_run0 0 0 3 10 (-86125526965401) false).map Grid.toRows)
private def box26070_7_gram1_left : Option (Grid 12) := box26070_7_gram1_leftRows.map Grid.ofRows
private theorem box26070_7_gram1_left_eq : splitChild? row26070Orientation.signs box26070_7_gram1_run0 0 0 3 10 (-86125526965401) false = box26070_7_gram1_left := by decide +kernel

private def box26070_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram1_run0 0 0 3 10 (-86125526965401) true).map Grid.toRows)
private def box26070_7_gram1_right : Option (Grid 12) := box26070_7_gram1_rightRows.map Grid.ofRows
private theorem box26070_7_gram1_right_eq : splitChild? row26070Orientation.signs box26070_7_gram1_run0 0 0 3 10 (-86125526965401) true = box26070_7_gram1_right := by decide +kernel

private def box26070_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram1_left.bind (run row26070Orientation.signs 14 0xa971a94071a991a7a197a0977093978387a1a940a197a093a983a073))).map Grid.toRows)
private def box26070_7_gram2_run0 : Option (Grid 12) := box26070_7_gram2_run0Rows.map Grid.ofRows
private theorem box26070_7_gram2_run0_eq : (box26070_7_gram1_left.bind (run row26070Orientation.signs 14 0xa971a94071a991a7a197a0977093978387a1a940a197a093a983a073)) = box26070_7_gram2_run0 := by decide +kernel

private theorem box26070_7_gram2_run : box26070_7_gram1_left.bind (run row26070Orientation.signs 14 0xa971a94071a991a7a197a0977093978387a1a940a197a093a983a073) = box26070_7_gram2_run0 :=
  box26070_7_gram2_run0_eq

def box26070_7_gram2 : Tree 12 := .close 14 0xa971a94071a991a7a197a0977093978387a1a940a197a093a983a073
private theorem box26070_7_gram2_checked : box26070_7_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box26070_7_gram2_run (by decide +kernel)

private def box26070_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram1_right.bind (run row26070Orientation.signs 6 0x83a787a1a197a94087a3a083))).map Grid.toRows)
private def box26070_7_gram3_run0 : Option (Grid 12) := box26070_7_gram3_run0Rows.map Grid.ofRows
private theorem box26070_7_gram3_run0_eq : (box26070_7_gram1_right.bind (run row26070Orientation.signs 6 0x83a787a1a197a94087a3a083)) = box26070_7_gram3_run0 := by decide +kernel

private theorem box26070_7_gram3_run : box26070_7_gram1_right.bind (run row26070Orientation.signs 6 0x83a787a1a197a94087a3a083) = box26070_7_gram3_run0 :=
  box26070_7_gram3_run0_eq

def box26070_7_gram3 : Tree 12 := .close 6 0x83a787a1a197a94087a3a083
private theorem box26070_7_gram3_checked : box26070_7_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box26070_7_gram3_run (by decide +kernel)

def box26070_7_gram1 : Tree 12 := .split 4 0xa395954154a1a041 3 10 (-86125526965401) box26070_7_gram2 box26070_7_gram3
private theorem box26070_7_gram1_checked : box26070_7_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_7_gram1_run box26070_7_gram1_left_eq box26070_7_gram1_right_eq box26070_7_gram2_checked box26070_7_gram3_checked

private def box26070_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram0_right.bind (run row26070Orientation.signs 15 0x21303210327121303210327121303210327121303210b1a5ba8132712130))).map Grid.toRows)
private def box26070_7_gram4_run0 : Option (Grid 12) := box26070_7_gram4_run0Rows.map Grid.ofRows
private theorem box26070_7_gram4_run0_eq : (box26070_7_gram0_right.bind (run row26070Orientation.signs 15 0x21303210327121303210327121303210327121303210b1a5ba8132712130)) = box26070_7_gram4_run0 := by decide +kernel

private theorem box26070_7_gram4_run : box26070_7_gram0_right.bind (run row26070Orientation.signs 15 0x21303210327121303210327121303210327121303210b1a5ba8132712130) = box26070_7_gram4_run0 :=
  box26070_7_gram4_run0_eq

private def box26070_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram4_run0 0 0 3 10 (-91843299121956) false).map Grid.toRows)
private def box26070_7_gram4_left : Option (Grid 12) := box26070_7_gram4_leftRows.map Grid.ofRows
private theorem box26070_7_gram4_left_eq : splitChild? row26070Orientation.signs box26070_7_gram4_run0 0 0 3 10 (-91843299121956) false = box26070_7_gram4_left := by decide +kernel

private def box26070_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram4_run0 0 0 3 10 (-91843299121956) true).map Grid.toRows)
private def box26070_7_gram4_right : Option (Grid 12) := box26070_7_gram4_rightRows.map Grid.ofRows
private theorem box26070_7_gram4_right_eq : splitChild? row26070Orientation.signs box26070_7_gram4_run0 0 0 3 10 (-91843299121956) true = box26070_7_gram4_right := by decide +kernel

private def box26070_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram4_left.bind (run row26070Orientation.signs 15 0x9571819397839840405154a354a14390a1305097a073a39595a391a3a093))).map Grid.toRows)
private def box26070_7_gram5_run0 : Option (Grid 12) := box26070_7_gram5_run0Rows.map Grid.ofRows
private theorem box26070_7_gram5_run0_eq : (box26070_7_gram4_left.bind (run row26070Orientation.signs 15 0x9571819397839840405154a354a14390a1305097a073a39595a391a3a093)) = box26070_7_gram5_run0 := by decide +kernel

private theorem box26070_7_gram5_run : box26070_7_gram4_left.bind (run row26070Orientation.signs 15 0x9571819397839840405154a354a14390a1305097a073a39595a391a3a093) = box26070_7_gram5_run0 :=
  box26070_7_gram5_run0_eq

private def box26070_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram5_run0 0 0 3 10 (-120278758603401) false).map Grid.toRows)
private def box26070_7_gram5_left : Option (Grid 12) := box26070_7_gram5_leftRows.map Grid.ofRows
private theorem box26070_7_gram5_left_eq : splitChild? row26070Orientation.signs box26070_7_gram5_run0 0 0 3 10 (-120278758603401) false = box26070_7_gram5_left := by decide +kernel

private def box26070_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram5_run0 0 0 3 10 (-120278758603401) true).map Grid.toRows)
private def box26070_7_gram5_right : Option (Grid 12) := box26070_7_gram5_rightRows.map Grid.ofRows
private theorem box26070_7_gram5_right_eq : splitChild? row26070Orientation.signs box26070_7_gram5_run0 0 0 3 10 (-120278758603401) true = box26070_7_gram5_right := by decide +kernel

private def box26070_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram5_left.bind (run row26070Orientation.signs 1 0xa031))).map Grid.toRows)
private def box26070_7_gram6_run0 : Option (Grid 12) := box26070_7_gram6_run0Rows.map Grid.ofRows
private theorem box26070_7_gram6_run0_eq : (box26070_7_gram5_left.bind (run row26070Orientation.signs 1 0xa031)) = box26070_7_gram6_run0 := by decide +kernel

private theorem box26070_7_gram6_run : box26070_7_gram5_left.bind (run row26070Orientation.signs 1 0xa031) = box26070_7_gram6_run0 :=
  box26070_7_gram6_run0_eq

def box26070_7_gram6 : Tree 12 := .close 1 0xa031
private theorem box26070_7_gram6_checked : box26070_7_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box26070_7_gram6_run (by decide +kernel)

private def box26070_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram5_right.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b971957192718271b72198a084a0a94075a9819397838073b781b2814081827198a084a0a940b7a887a395a390a3a073))).map Grid.toRows)
private def box26070_7_gram7_run0 : Option (Grid 12) := box26070_7_gram7_run0Rows.map Grid.ofRows
private theorem box26070_7_gram7_run0_eq : (box26070_7_gram5_right.bind (run row26070Orientation.signs 32 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b971957192718271b72198a084a0a94075a9819397838073b781b2814081827198a084a0a940b7a887a395a390a3a073)) = box26070_7_gram7_run0 := by decide +kernel

private def box26070_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram7_run0.bind (run row26070Orientation.signs 14 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a940))).map Grid.toRows)
private def box26070_7_gram7_run32 : Option (Grid 12) := box26070_7_gram7_run32Rows.map Grid.ofRows
private theorem box26070_7_gram7_run32_eq : (box26070_7_gram7_run0.bind (run row26070Orientation.signs 14 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a940)) = box26070_7_gram7_run32 := by decide +kernel

private theorem box26070_7_gram7_run : box26070_7_gram5_right.bind (run row26070Orientation.signs 46 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b971957192718271b72198a084a0a94075a9819397838073b781b2814081827198a084a0a940b7a887a395a390a3a073) = box26070_7_gram7_run32 :=
  run_from_eq row26070Orientation.signs 32 14 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b971957192718271b72198a084a0a94075a9819397838073b781b2814081827198a084a0a940b7a887a395a390a3a073 box26070_7_gram7_run0_eq (box26070_7_gram7_run32_eq)

def box26070_7_gram7 : Tree 12 := .close 46 0x21b882a7a29792b6b296b975b28195718271b72192a082a0a290a94075a9a29792b6b29681939783b2814081b971957192718271b72198a084a0a94075a9819397838073b781b2814081827198a084a0a940b7a887a395a390a3a073
private theorem box26070_7_gram7_checked : box26070_7_gram7.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box26070_7_gram7_run (by decide +kernel)

def box26070_7_gram5 : Tree 12 := .split 15 0x9571819397839840405154a354a14390a1305097a073a39595a391a3a093 3 10 (-120278758603401) box26070_7_gram6 box26070_7_gram7
private theorem box26070_7_gram5_checked : box26070_7_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box26070_7_gram5_run box26070_7_gram5_left_eq box26070_7_gram5_right_eq box26070_7_gram6_checked box26070_7_gram7_checked

private theorem box26070_7_gram8_run : box26070_7_gram4_right.bind (run row26070Orientation.signs 0 0x0) = box26070_7_gram4_right :=
  run_from_zero row26070Orientation.signs 0 box26070_7_gram4_right

private def box26070_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram4_right 0 0 1 10 (135430266390405) false).map Grid.toRows)
private def box26070_7_gram8_left : Option (Grid 12) := box26070_7_gram8_leftRows.map Grid.ofRows
private theorem box26070_7_gram8_left_eq : splitChild? row26070Orientation.signs box26070_7_gram4_right 0 0 1 10 (135430266390405) false = box26070_7_gram8_left := by decide +kernel

private def box26070_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram4_right 0 0 1 10 (135430266390405) true).map Grid.toRows)
private def box26070_7_gram8_right : Option (Grid 12) := box26070_7_gram8_rightRows.map Grid.ofRows
private theorem box26070_7_gram8_right_eq : splitChild? row26070Orientation.signs box26070_7_gram4_right 0 0 1 10 (135430266390405) true = box26070_7_gram8_right := by decide +kernel

private def box26070_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram8_left.bind (run row26070Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box26070_7_gram9_run0 : Option (Grid 12) := box26070_7_gram9_run0Rows.map Grid.ofRows
private theorem box26070_7_gram9_run0_eq : (box26070_7_gram8_left.bind (run row26070Orientation.signs 1 0x54a1)) = box26070_7_gram9_run0 := by decide +kernel

private theorem box26070_7_gram9_run : box26070_7_gram8_left.bind (run row26070Orientation.signs 1 0x54a1) = box26070_7_gram9_run0 :=
  box26070_7_gram9_run0_eq

private def box26070_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram9_run0 0 0 3 10 (-57037166760024) false).map Grid.toRows)
private def box26070_7_gram9_left : Option (Grid 12) := box26070_7_gram9_leftRows.map Grid.ofRows
private theorem box26070_7_gram9_left_eq : splitChild? row26070Orientation.signs box26070_7_gram9_run0 0 0 3 10 (-57037166760024) false = box26070_7_gram9_left := by decide +kernel

private def box26070_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram9_run0 0 0 3 10 (-57037166760024) true).map Grid.toRows)
private def box26070_7_gram9_right : Option (Grid 12) := box26070_7_gram9_rightRows.map Grid.ofRows
private theorem box26070_7_gram9_right_eq : splitChild? row26070Orientation.signs box26070_7_gram9_run0 0 0 3 10 (-57037166760024) true = box26070_7_gram9_right := by decide +kernel

private def box26070_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram9_left.bind (run row26070Orientation.signs 5 0x82714051509787a395a3))).map Grid.toRows)
private def box26070_7_gram10_run0 : Option (Grid 12) := box26070_7_gram10_run0Rows.map Grid.ofRows
private theorem box26070_7_gram10_run0_eq : (box26070_7_gram9_left.bind (run row26070Orientation.signs 5 0x82714051509787a395a3)) = box26070_7_gram10_run0 := by decide +kernel

private theorem box26070_7_gram10_run : box26070_7_gram9_left.bind (run row26070Orientation.signs 5 0x82714051509787a395a3) = box26070_7_gram10_run0 :=
  box26070_7_gram10_run0_eq

private def box26070_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram10_run0 0 0 1 10 (116563727725019) false).map Grid.toRows)
private def box26070_7_gram10_left : Option (Grid 12) := box26070_7_gram10_leftRows.map Grid.ofRows
private theorem box26070_7_gram10_left_eq : splitChild? row26070Orientation.signs box26070_7_gram10_run0 0 0 1 10 (116563727725019) false = box26070_7_gram10_left := by decide +kernel

private def box26070_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram10_run0 0 0 1 10 (116563727725019) true).map Grid.toRows)
private def box26070_7_gram10_right : Option (Grid 12) := box26070_7_gram10_rightRows.map Grid.ofRows
private theorem box26070_7_gram10_right_eq : splitChild? row26070Orientation.signs box26070_7_gram10_run0 0 0 1 10 (116563727725019) true = box26070_7_gram10_right := by decide +kernel

private def box26070_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram10_left.bind (run row26070Orientation.signs 3 0xa051405154a1))).map Grid.toRows)
private def box26070_7_gram11_run0 : Option (Grid 12) := box26070_7_gram11_run0Rows.map Grid.ofRows
private theorem box26070_7_gram11_run0_eq : (box26070_7_gram10_left.bind (run row26070Orientation.signs 3 0xa051405154a1)) = box26070_7_gram11_run0 := by decide +kernel

private theorem box26070_7_gram11_run : box26070_7_gram10_left.bind (run row26070Orientation.signs 3 0xa051405154a1) = box26070_7_gram11_run0 :=
  box26070_7_gram11_run0_eq

private def box26070_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram11_run0 0 0 3 10 (-74440232940990) false).map Grid.toRows)
private def box26070_7_gram11_left : Option (Grid 12) := box26070_7_gram11_leftRows.map Grid.ofRows
private theorem box26070_7_gram11_left_eq : splitChild? row26070Orientation.signs box26070_7_gram11_run0 0 0 3 10 (-74440232940990) false = box26070_7_gram11_left := by decide +kernel

private def box26070_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_7_gram11_run0 0 0 3 10 (-74440232940990) true).map Grid.toRows)
private def box26070_7_gram11_right : Option (Grid 12) := box26070_7_gram11_rightRows.map Grid.ofRows
private theorem box26070_7_gram11_right_eq : splitChild? row26070Orientation.signs box26070_7_gram11_run0 0 0 3 10 (-74440232940990) true = box26070_7_gram11_right := by decide +kernel

private def box26070_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram11_left.bind (run row26070Orientation.signs 32 0x21b8b296b1a5b975ba21b72192a0b296b97592a1a271b7212180a29792b6b296b781b281b971927182712180819397838271954191a0a940b7a898a387a390a3a093a073))).map Grid.toRows)
private def box26070_7_gram12_run0 : Option (Grid 12) := box26070_7_gram12_run0Rows.map Grid.ofRows
private theorem box26070_7_gram12_run0_eq : (box26070_7_gram11_left.bind (run row26070Orientation.signs 32 0x21b8b296b1a5b975ba21b72192a0b296b97592a1a271b7212180a29792b6b296b781b281b971927182712180819397838271954191a0a940b7a898a387a390a3a093a073)) = box26070_7_gram12_run0 := by decide +kernel

private def box26070_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram12_run0.bind (run row26070Orientation.signs 2 0x21b8b296))).map Grid.toRows)
private def box26070_7_gram12_run32 : Option (Grid 12) := box26070_7_gram12_run32Rows.map Grid.ofRows
private theorem box26070_7_gram12_run32_eq : (box26070_7_gram12_run0.bind (run row26070Orientation.signs 2 0x21b8b296)) = box26070_7_gram12_run32 := by decide +kernel

private theorem box26070_7_gram12_run : box26070_7_gram11_left.bind (run row26070Orientation.signs 34 0x21b8b296b1a5b975ba21b72192a0b296b97592a1a271b7212180a29792b6b296b781b281b971927182712180819397838271954191a0a940b7a898a387a390a3a093a073) = box26070_7_gram12_run32 :=
  run_from_eq row26070Orientation.signs 32 2 0x21b8b296b1a5b975ba21b72192a0b296b97592a1a271b7212180a29792b6b296b781b281b971927182712180819397838271954191a0a940b7a898a387a390a3a093a073 box26070_7_gram12_run0_eq (box26070_7_gram12_run32_eq)

def box26070_7_gram12 : Tree 12 := .close 34 0x21b8b296b1a5b975ba21b72192a0b296b97592a1a271b7212180a29792b6b296b781b281b971927182712180819397838271954191a0a940b7a898a387a390a3a093a073
private theorem box26070_7_gram12_checked : box26070_7_gram12.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box26070_7_gram12_run (by decide +kernel)

private def box26070_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram11_right.bind (run row26070Orientation.signs 3 0x30a1a083a031))).map Grid.toRows)
private def box26070_7_gram13_run0 : Option (Grid 12) := box26070_7_gram13_run0Rows.map Grid.ofRows
private theorem box26070_7_gram13_run0_eq : (box26070_7_gram11_right.bind (run row26070Orientation.signs 3 0x30a1a083a031)) = box26070_7_gram13_run0 := by decide +kernel

private theorem box26070_7_gram13_run : box26070_7_gram11_right.bind (run row26070Orientation.signs 3 0x30a1a083a031) = box26070_7_gram13_run0 :=
  box26070_7_gram13_run0_eq

def box26070_7_gram13 : Tree 12 := .close 3 0x30a1a083a031
private theorem box26070_7_gram13_checked : box26070_7_gram13.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box26070_7_gram13_run (by decide +kernel)

def box26070_7_gram11 : Tree 12 := .split 3 0xa051405154a1 3 10 (-74440232940990) box26070_7_gram12 box26070_7_gram13
private theorem box26070_7_gram11_checked : box26070_7_gram11.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box26070_7_gram11_run box26070_7_gram11_left_eq box26070_7_gram11_right_eq box26070_7_gram12_checked box26070_7_gram13_checked

private def box26070_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram10_right.bind (run row26070Orientation.signs 15 0x21b7219792b6b296b781b281b9719271b7a8b1a591a49783ba8121809840))).map Grid.toRows)
private def box26070_7_gram14_run0 : Option (Grid 12) := box26070_7_gram14_run0Rows.map Grid.ofRows
private theorem box26070_7_gram14_run0_eq : (box26070_7_gram10_right.bind (run row26070Orientation.signs 15 0x21b7219792b6b296b781b281b9719271b7a8b1a591a49783ba8121809840)) = box26070_7_gram14_run0 := by decide +kernel

private theorem box26070_7_gram14_run : box26070_7_gram10_right.bind (run row26070Orientation.signs 15 0x21b7219792b6b296b781b281b9719271b7a8b1a591a49783ba8121809840) = box26070_7_gram14_run0 :=
  box26070_7_gram14_run0_eq

def box26070_7_gram14 : Tree 12 := .close 15 0x21b7219792b6b296b781b281b9719271b7a8b1a591a49783ba8121809840
private theorem box26070_7_gram14_checked : box26070_7_gram14.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box26070_7_gram14_run (by decide +kernel)

def box26070_7_gram10 : Tree 12 := .split 5 0x82714051509787a395a3 1 10 (116563727725019) box26070_7_gram11 box26070_7_gram14
private theorem box26070_7_gram10_checked : box26070_7_gram10.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box26070_7_gram10_run box26070_7_gram10_left_eq box26070_7_gram10_right_eq box26070_7_gram11_checked box26070_7_gram14_checked

private def box26070_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram9_right.bind (run row26070Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box26070_7_gram15_run0 : Option (Grid 12) := box26070_7_gram15_run0Rows.map Grid.ofRows
private theorem box26070_7_gram15_run0_eq : (box26070_7_gram9_right.bind (run row26070Orientation.signs 1 0x87a3)) = box26070_7_gram15_run0 := by decide +kernel

private theorem box26070_7_gram15_run : box26070_7_gram9_right.bind (run row26070Orientation.signs 1 0x87a3) = box26070_7_gram15_run0 :=
  box26070_7_gram15_run0_eq

def box26070_7_gram15 : Tree 12 := .close 1 0x87a3
private theorem box26070_7_gram15_checked : box26070_7_gram15.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box26070_7_gram15_run (by decide +kernel)

def box26070_7_gram9 : Tree 12 := .split 1 0x54a1 3 10 (-57037166760024) box26070_7_gram10 box26070_7_gram15
private theorem box26070_7_gram9_checked : box26070_7_gram9.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box26070_7_gram9_run box26070_7_gram9_left_eq box26070_7_gram9_right_eq box26070_7_gram10_checked box26070_7_gram15_checked

private def box26070_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_7_gram8_right.bind (run row26070Orientation.signs 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81))).map Grid.toRows)
private def box26070_7_gram16_run0 : Option (Grid 12) := box26070_7_gram16_run0Rows.map Grid.ofRows
private theorem box26070_7_gram16_run0_eq : (box26070_7_gram8_right.bind (run row26070Orientation.signs 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81)) = box26070_7_gram16_run0 := by decide +kernel

private theorem box26070_7_gram16_run : box26070_7_gram8_right.bind (run row26070Orientation.signs 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81) = box26070_7_gram16_run0 :=
  box26070_7_gram16_run0_eq

def box26070_7_gram16 : Tree 12 := .close 10 0xb2969276b971b2719271b7a8b1a591a487a1ba81
private theorem box26070_7_gram16_checked : box26070_7_gram16.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box26070_7_gram16_run (by decide +kernel)

def box26070_7_gram8 : Tree 12 := .split 0 0x0 1 10 (135430266390405) box26070_7_gram9 box26070_7_gram16
private theorem box26070_7_gram8_checked : box26070_7_gram8.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box26070_7_gram8_run box26070_7_gram8_left_eq box26070_7_gram8_right_eq box26070_7_gram9_checked box26070_7_gram16_checked

def box26070_7_gram4 : Tree 12 := .split 15 0x21303210327121303210327121303210327121303210b1a5ba8132712130 3 10 (-91843299121956) box26070_7_gram5 box26070_7_gram8
private theorem box26070_7_gram4_checked : box26070_7_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_7_gram4_run box26070_7_gram4_left_eq box26070_7_gram4_right_eq box26070_7_gram5_checked box26070_7_gram8_checked

def box26070_7_gram0 : Tree 12 := .split 12 0xa194a9848193957132719541543143809840823021303210 1 10 (97697189059634) box26070_7_gram1 box26070_7_gram4
private theorem box26070_7_gram0_checked : box26070_7_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_7_start = true :=
  Tree.checkToFrom_split_eq box26070_7_gram0_run box26070_7_gram0_left_eq box26070_7_gram0_right_eq box26070_7_gram1_checked box26070_7_gram4_checked

def box26070_7 : CoherenceTree 12 := .box box26070_7_gram0

theorem box26070_7_checked : box26070_7.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box26070_7_gram0)
    box26070_7_start_eq box26070_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
