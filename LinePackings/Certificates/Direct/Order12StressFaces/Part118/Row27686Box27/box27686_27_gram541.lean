module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram541_run : box27686_27_gram540_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram540_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram540_left

private def box27686_27_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram540_left 0 0 1 7 (-99841689864211) false).map Grid.toRows)
private def box27686_27_gram541_left : Option (Grid 12) := box27686_27_gram541_leftRows.map Grid.ofRows
private theorem box27686_27_gram541_left_eq : splitChild? row27686Orientation.signs box27686_27_gram540_left 0 0 1 7 (-99841689864211) false = box27686_27_gram541_left := by decide +kernel

private def box27686_27_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram540_left 0 0 1 7 (-99841689864211) true).map Grid.toRows)
private def box27686_27_gram541_right : Option (Grid 12) := box27686_27_gram541_rightRows.map Grid.ofRows
private theorem box27686_27_gram541_right_eq : splitChild? row27686Orientation.signs box27686_27_gram540_left 0 0 1 7 (-99841689864211) true = box27686_27_gram541_right := by decide +kernel

private def box27686_27_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram541_left.bind (run row27686Orientation.signs 6 0x983184314031914343717341))).map Grid.toRows)
private def box27686_27_gram542_run0 : Option (Grid 12) := box27686_27_gram542_run0Rows.map Grid.ofRows
private theorem box27686_27_gram542_run0_eq : (box27686_27_gram541_left.bind (run row27686Orientation.signs 6 0x983184314031914343717341)) = box27686_27_gram542_run0 := by decide +kernel

private theorem box27686_27_gram542_run : box27686_27_gram541_left.bind (run row27686Orientation.signs 6 0x983184314031914343717341) = box27686_27_gram542_run0 :=
  box27686_27_gram542_run0_eq

private def box27686_27_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram542_run0 0 0 1 10 (128656295483421) false).map Grid.toRows)
private def box27686_27_gram542_left : Option (Grid 12) := box27686_27_gram542_leftRows.map Grid.ofRows
private theorem box27686_27_gram542_left_eq : splitChild? row27686Orientation.signs box27686_27_gram542_run0 0 0 1 10 (128656295483421) false = box27686_27_gram542_left := by decide +kernel

private def box27686_27_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram542_run0 0 0 1 10 (128656295483421) true).map Grid.toRows)
private def box27686_27_gram542_right : Option (Grid 12) := box27686_27_gram542_rightRows.map Grid.ofRows
private theorem box27686_27_gram542_right_eq : splitChild? row27686Orientation.signs box27686_27_gram542_run0 0 0 1 10 (128656295483421) true = box27686_27_gram542_right := by decide +kernel

private def box27686_27_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram542_left.bind (run row27686Orientation.signs 14 0x9840849380918471984087a380a384938471a341a04187a3a471a341))).map Grid.toRows)
private def box27686_27_gram543_run0 : Option (Grid 12) := box27686_27_gram543_run0Rows.map Grid.ofRows
private theorem box27686_27_gram543_run0_eq : (box27686_27_gram542_left.bind (run row27686Orientation.signs 14 0x9840849380918471984087a380a384938471a341a04187a3a471a341)) = box27686_27_gram543_run0 := by decide +kernel

private theorem box27686_27_gram543_run : box27686_27_gram542_left.bind (run row27686Orientation.signs 14 0x9840849380918471984087a380a384938471a341a04187a3a471a341) = box27686_27_gram543_run0 :=
  box27686_27_gram543_run0_eq

private def box27686_27_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram543_run0 0 0 1 7 (-109218362575550) false).map Grid.toRows)
private def box27686_27_gram543_left : Option (Grid 12) := box27686_27_gram543_leftRows.map Grid.ofRows
private theorem box27686_27_gram543_left_eq : splitChild? row27686Orientation.signs box27686_27_gram543_run0 0 0 1 7 (-109218362575550) false = box27686_27_gram543_left := by decide +kernel

private def box27686_27_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram543_run0 0 0 1 7 (-109218362575550) true).map Grid.toRows)
private def box27686_27_gram543_right : Option (Grid 12) := box27686_27_gram543_rightRows.map Grid.ofRows
private theorem box27686_27_gram543_right_eq : splitChild? row27686Orientation.signs box27686_27_gram543_run0 0 0 1 7 (-109218362575550) true = box27686_27_gram543_right := by decide +kernel

private def box27686_27_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram543_left.bind (run row27686Orientation.signs 14 0x7341431040a8a094a08480a38493a983a073a471a371437173417031))).map Grid.toRows)
private def box27686_27_gram544_run0 : Option (Grid 12) := box27686_27_gram544_run0Rows.map Grid.ofRows
private theorem box27686_27_gram544_run0_eq : (box27686_27_gram543_left.bind (run row27686Orientation.signs 14 0x7341431040a8a094a08480a38493a983a073a471a371437173417031)) = box27686_27_gram544_run0 := by decide +kernel

private theorem box27686_27_gram544_run : box27686_27_gram543_left.bind (run row27686Orientation.signs 14 0x7341431040a8a094a08480a38493a983a073a471a371437173417031) = box27686_27_gram544_run0 :=
  box27686_27_gram544_run0_eq

def box27686_27_gram544 : Tree 12 := .close 14 0x7341431040a8a094a08480a38493a983a073a471a371437173417031
private theorem box27686_27_gram544_checked : box27686_27_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram543_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram544_run (by decide +kernel)

private def box27686_27_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram543_right.bind (run row27686Orientation.signs 18 0x93a8a9839873a940974097a387a3a341a04170314031a940a983a073a471a37143717341))).map Grid.toRows)
private def box27686_27_gram545_run0 : Option (Grid 12) := box27686_27_gram545_run0Rows.map Grid.ofRows
private theorem box27686_27_gram545_run0_eq : (box27686_27_gram543_right.bind (run row27686Orientation.signs 18 0x93a8a9839873a940974097a387a3a341a04170314031a940a983a073a471a37143717341)) = box27686_27_gram545_run0 := by decide +kernel

private theorem box27686_27_gram545_run : box27686_27_gram543_right.bind (run row27686Orientation.signs 18 0x93a8a9839873a940974097a387a3a341a04170314031a940a983a073a471a37143717341) = box27686_27_gram545_run0 :=
  box27686_27_gram545_run0_eq

def box27686_27_gram545 : Tree 12 := .close 18 0x93a8a9839873a940974097a387a3a341a04170314031a940a983a073a471a37143717341
private theorem box27686_27_gram545_checked : box27686_27_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram545_run (by decide +kernel)

def box27686_27_gram543 : Tree 12 := .split 14 0x9840849380918471984087a380a384938471a341a04187a3a471a341 1 7 (-109218362575550) box27686_27_gram544 box27686_27_gram545
private theorem box27686_27_gram543_checked : box27686_27_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram543_run box27686_27_gram543_left_eq box27686_27_gram543_right_eq box27686_27_gram544_checked box27686_27_gram545_checked

private def box27686_27_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram542_right.bind (run row27686Orientation.signs 9 0x98408091847187a380a38493a041a471a371))).map Grid.toRows)
private def box27686_27_gram546_run0 : Option (Grid 12) := box27686_27_gram546_run0Rows.map Grid.ofRows
private theorem box27686_27_gram546_run0_eq : (box27686_27_gram542_right.bind (run row27686Orientation.signs 9 0x98408091847187a380a38493a041a471a371)) = box27686_27_gram546_run0 := by decide +kernel

private theorem box27686_27_gram546_run : box27686_27_gram542_right.bind (run row27686Orientation.signs 9 0x98408091847187a380a38493a041a471a371) = box27686_27_gram546_run0 :=
  box27686_27_gram546_run0_eq

private def box27686_27_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram546_run0 0 0 1 7 (-109218362575550) false).map Grid.toRows)
private def box27686_27_gram546_left : Option (Grid 12) := box27686_27_gram546_leftRows.map Grid.ofRows
private theorem box27686_27_gram546_left_eq : splitChild? row27686Orientation.signs box27686_27_gram546_run0 0 0 1 7 (-109218362575550) false = box27686_27_gram546_left := by decide +kernel

private def box27686_27_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram546_run0 0 0 1 7 (-109218362575550) true).map Grid.toRows)
private def box27686_27_gram546_right : Option (Grid 12) := box27686_27_gram546_rightRows.map Grid.ofRows
private theorem box27686_27_gram546_right_eq : splitChild? row27686Orientation.signs box27686_27_gram546_run0 0 0 1 7 (-109218362575550) true = box27686_27_gram546_right := by decide +kernel

private def box27686_27_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram546_left.bind (run row27686Orientation.signs 31 0x85b995b885a484939873b57395738573b398b79497a387a3a983b78398738571547153718741a341974087a38493904375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_27_gram547_run0 : Option (Grid 12) := box27686_27_gram547_run0Rows.map Grid.ofRows
private theorem box27686_27_gram547_run0_eq : (box27686_27_gram546_left.bind (run row27686Orientation.signs 31 0x85b995b885a484939873b57395738573b398b79497a387a3a983b78398738571547153718741a341974087a38493904375a1a471a3714371734197317031)) = box27686_27_gram547_run0 := by decide +kernel

private theorem box27686_27_gram547_run : box27686_27_gram546_left.bind (run row27686Orientation.signs 31 0x85b995b885a484939873b57395738573b398b79497a387a3a983b78398738571547153718741a341974087a38493904375a1a471a3714371734197317031) = box27686_27_gram547_run0 :=
  box27686_27_gram547_run0_eq

def box27686_27_gram547 : Tree 12 := .close 31 0x85b995b885a484939873b57395738573b398b79497a387a3a983b78398738571547153718741a341974087a38493904375a1a471a3714371734197317031
private theorem box27686_27_gram547_checked : box27686_27_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram547_run (by decide +kernel)

private def box27686_27_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram546_right.bind (run row27686Orientation.signs 32 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041973150313270a94097409140b39887a3a98398735273904354715371a341a041973170314031927032709740914087a3a07375a1a471a3714371734197317031))).map Grid.toRows)
private def box27686_27_gram548_run0 : Option (Grid 12) := box27686_27_gram548_run0Rows.map Grid.ofRows
private theorem box27686_27_gram548_run0_eq : (box27686_27_gram546_right.bind (run row27686Orientation.signs 32 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041973150313270a94097409140b39887a3a98398735273904354715371a341a041973170314031927032709740914087a3a07375a1a471a3714371734197317031)) = box27686_27_gram548_run0 := by decide +kernel

private def box27686_27_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram548_run0.bind (run row27686Orientation.signs 32 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041))).map Grid.toRows)
private def box27686_27_gram548_run32 : Option (Grid 12) := box27686_27_gram548_run32Rows.map Grid.ofRows
private theorem box27686_27_gram548_run32_eq : (box27686_27_gram548_run0.bind (run row27686Orientation.signs 32 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041)) = box27686_27_gram548_run32 := by decide +kernel

private def box27686_27_gram548_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram548_run32.bind (run row27686Orientation.signs 6 0x73b575b3b573b763763263b9))).map Grid.toRows)
private def box27686_27_gram548_run64 : Option (Grid 12) := box27686_27_gram548_run64Rows.map Grid.ofRows
private theorem box27686_27_gram548_run64_eq : (box27686_27_gram548_run32.bind (run row27686Orientation.signs 6 0x73b575b3b573b763763263b9)) = box27686_27_gram548_run64 := by decide +kernel

private theorem box27686_27_gram548_run : box27686_27_gram546_right.bind (run row27686Orientation.signs 70 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041973150313270a94097409140b39887a3a98398735273904354715371a341a041973170314031927032709740914087a3a07375a1a471a3714371734197317031) = box27686_27_gram548_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041973150313270a94097409140b39887a3a98398735273904354715371a341a041973170314031927032709740914087a3a07375a1a471a3714371734197317031 box27686_27_gram548_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041 box27686_27_gram548_run32_eq (box27686_27_gram548_run64_eq))

def box27686_27_gram548 : Tree 12 := .close 70 0x73b575b3b573b763763263b9b3a9a9b8b7a8b375b79296a1ba90a620b7a861a5b265b065b573a65363526052ba81b7816320b398b198b79492a38793b193b0939873a2735273917360525041973150313270a94097409140b39887a3a98398735273904354715371a341a041973170314031927032709740914087a3a07375a1a471a3714371734197317031
private theorem box27686_27_gram548_checked : box27686_27_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram548_run (by decide +kernel)

def box27686_27_gram546 : Tree 12 := .split 9 0x98408091847187a380a38493a041a471a371 1 7 (-109218362575550) box27686_27_gram547 box27686_27_gram548
private theorem box27686_27_gram546_checked : box27686_27_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram546_run box27686_27_gram546_left_eq box27686_27_gram546_right_eq box27686_27_gram547_checked box27686_27_gram548_checked

def box27686_27_gram542 : Tree 12 := .split 6 0x983184314031914343717341 1 10 (128656295483421) box27686_27_gram543 box27686_27_gram546
private theorem box27686_27_gram542_checked : box27686_27_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram542_run box27686_27_gram542_left_eq box27686_27_gram542_right_eq box27686_27_gram543_checked box27686_27_gram546_checked

private def box27686_27_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram541_right.bind (run row27686Orientation.signs 6 0x983150314031914353714371))).map Grid.toRows)
private def box27686_27_gram549_run0 : Option (Grid 12) := box27686_27_gram549_run0Rows.map Grid.ofRows
private theorem box27686_27_gram549_run0_eq : (box27686_27_gram541_right.bind (run row27686Orientation.signs 6 0x983150314031914353714371)) = box27686_27_gram549_run0 := by decide +kernel

private theorem box27686_27_gram549_run : box27686_27_gram541_right.bind (run row27686Orientation.signs 6 0x983150314031914353714371) = box27686_27_gram549_run0 :=
  box27686_27_gram549_run0_eq

private def box27686_27_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram549_run0 0 0 1 10 (128656295483421) false).map Grid.toRows)
private def box27686_27_gram549_left : Option (Grid 12) := box27686_27_gram549_leftRows.map Grid.ofRows
private theorem box27686_27_gram549_left_eq : splitChild? row27686Orientation.signs box27686_27_gram549_run0 0 0 1 10 (128656295483421) false = box27686_27_gram549_left := by decide +kernel

private def box27686_27_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram549_run0 0 0 1 10 (128656295483421) true).map Grid.toRows)
private def box27686_27_gram549_right : Option (Grid 12) := box27686_27_gram549_rightRows.map Grid.ofRows
private theorem box27686_27_gram549_right_eq : splitChild? row27686Orientation.signs box27686_27_gram549_run0 0 0 1 10 (128656295483421) true = box27686_27_gram549_right := by decide +kernel

private theorem box27686_27_gram550_run : box27686_27_gram549_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram549_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram549_left

private def box27686_27_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram549_left 0 0 3 7 (-35983902748733) false).map Grid.toRows)
private def box27686_27_gram550_left : Option (Grid 12) := box27686_27_gram550_leftRows.map Grid.ofRows
private theorem box27686_27_gram550_left_eq : splitChild? row27686Orientation.signs box27686_27_gram549_left 0 0 3 7 (-35983902748733) false = box27686_27_gram550_left := by decide +kernel

private def box27686_27_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram549_left 0 0 3 7 (-35983902748733) true).map Grid.toRows)
private def box27686_27_gram550_right : Option (Grid 12) := box27686_27_gram550_rightRows.map Grid.ofRows
private theorem box27686_27_gram550_right_eq : splitChild? row27686Orientation.signs box27686_27_gram549_left 0 0 3 7 (-35983902748733) true = box27686_27_gram550_right := by decide +kernel

private def box27686_27_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram550_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_27_gram551_run0 : Option (Grid 12) := box27686_27_gram551_run0Rows.map Grid.ofRows
private theorem box27686_27_gram551_run0_eq : (box27686_27_gram550_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_27_gram551_run0 := by decide +kernel

private theorem box27686_27_gram551_run : box27686_27_gram550_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_27_gram551_run0 :=
  box27686_27_gram551_run0_eq

def box27686_27_gram551 : Tree 12 := .close 2 0x31744371
private theorem box27686_27_gram551_checked : box27686_27_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram550_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram551_run (by decide +kernel)

private def box27686_27_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram550_right.bind (run row27686Orientation.signs 5 0x8493327087a3a3717031))).map Grid.toRows)
private def box27686_27_gram552_run0 : Option (Grid 12) := box27686_27_gram552_run0Rows.map Grid.ofRows
private theorem box27686_27_gram552_run0_eq : (box27686_27_gram550_right.bind (run row27686Orientation.signs 5 0x8493327087a3a3717031)) = box27686_27_gram552_run0 := by decide +kernel

private theorem box27686_27_gram552_run : box27686_27_gram550_right.bind (run row27686Orientation.signs 5 0x8493327087a3a3717031) = box27686_27_gram552_run0 :=
  box27686_27_gram552_run0_eq

private def box27686_27_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram552_run0 0 0 1 7 (-90465017152872) false).map Grid.toRows)
private def box27686_27_gram552_left : Option (Grid 12) := box27686_27_gram552_leftRows.map Grid.ofRows
private theorem box27686_27_gram552_left_eq : splitChild? row27686Orientation.signs box27686_27_gram552_run0 0 0 1 7 (-90465017152872) false = box27686_27_gram552_left := by decide +kernel

private def box27686_27_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram552_run0 0 0 1 7 (-90465017152872) true).map Grid.toRows)
private def box27686_27_gram552_right : Option (Grid 12) := box27686_27_gram552_rightRows.map Grid.ofRows
private theorem box27686_27_gram552_right_eq : splitChild? row27686Orientation.signs box27686_27_gram552_run0 0 0 1 7 (-90465017152872) true = box27686_27_gram552_right := by decide +kernel

private def box27686_27_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram552_left.bind (run row27686Orientation.signs 32 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a94097406320b398b79487a387938493a98398735273605254715371a341a04197314031327098409740a67587a35273a0738073914375a1a4718471a371437197317031))).map Grid.toRows)
private def box27686_27_gram553_run0 : Option (Grid 12) := box27686_27_gram553_run0Rows.map Grid.ofRows
private theorem box27686_27_gram553_run0_eq : (box27686_27_gram552_left.bind (run row27686Orientation.signs 32 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a94097406320b398b79487a387938493a98398735273605254715371a341a04197314031327098409740a67587a35273a0738073914375a1a4718471a371437197317031)) = box27686_27_gram553_run0 := by decide +kernel

private def box27686_27_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram553_run0.bind (run row27686Orientation.signs 20 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a9409740))).map Grid.toRows)
private def box27686_27_gram553_run32 : Option (Grid 12) := box27686_27_gram553_run32Rows.map Grid.ofRows
private theorem box27686_27_gram553_run32_eq : (box27686_27_gram553_run0.bind (run row27686Orientation.signs 20 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a9409740)) = box27686_27_gram553_run32 := by decide +kernel

private theorem box27686_27_gram553_run : box27686_27_gram552_left.bind (run row27686Orientation.signs 52 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a94097406320b398b79487a387938493a98398735273605254715371a341a04197314031327098409740a67587a35273a0738073914375a1a4718471a371437197317031) = box27686_27_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a94097406320b398b79487a387938493a98398735273605254715371a341a04197314031327098409740a67587a35273a0738073914375a1a4718471a371437197317031 box27686_27_gram553_run0_eq (box27686_27_gram553_run32_eq)

def box27686_27_gram553 : Tree 12 := .close 52 0x845185b995b696a3b573857396a1b78163b8b398b19861a5b193987395738173a6536352a94097406320b398b79487a387938493a98398735273605254715371a341a04197314031327098409740a67587a35273a0738073914375a1a4718471a371437197317031
private theorem box27686_27_gram553_checked : box27686_27_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram553_run (by decide +kernel)

private def box27686_27_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram552_right.bind (run row27686Orientation.signs 32 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a9409740914021306320321052732173904360525371a04197314031327098408493a983527380739853954391439043a07287a175a154a18571a4718471a371537143717031))).map Grid.toRows)
private def box27686_27_gram554_run0 : Option (Grid 12) := box27686_27_gram554_run0Rows.map Grid.ofRows
private theorem box27686_27_gram554_run0_eq : (box27686_27_gram552_right.bind (run row27686Orientation.signs 32 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a9409740914021306320321052732173904360525371a04197314031327098408493a983527380739853954391439043a07287a175a154a18571a4718471a371537143717031)) = box27686_27_gram554_run0 := by decide +kernel

private def box27686_27_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram554_run0.bind (run row27686Orientation.signs 32 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a94097409140))).map Grid.toRows)
private def box27686_27_gram554_run32 : Option (Grid 12) := box27686_27_gram554_run32Rows.map Grid.ofRows
private theorem box27686_27_gram554_run32_eq : (box27686_27_gram554_run0.bind (run row27686Orientation.signs 32 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a94097409140)) = box27686_27_gram554_run32 := by decide +kernel

private theorem box27686_27_gram554_run : box27686_27_gram552_right.bind (run row27686Orientation.signs 64 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a9409740914021306320321052732173904360525371a04197314031327098408493a983527380739853954391439043a07287a175a154a18571a4718471a371537143717031) = box27686_27_gram554_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a9409740914021306320321052732173904360525371a04197314031327098408493a983527380739853954391439043a07287a175a154a18571a4718471a371537143717031 box27686_27_gram554_run0_eq (box27686_27_gram554_run32_eq)

private def box27686_27_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram554_run32 0 0 1 10 (123625665385154) false).map Grid.toRows)
private def box27686_27_gram554_left : Option (Grid 12) := box27686_27_gram554_leftRows.map Grid.ofRows
private theorem box27686_27_gram554_left_eq : splitChild? row27686Orientation.signs box27686_27_gram554_run32 0 0 1 10 (123625665385154) false = box27686_27_gram554_left := by decide +kernel

private def box27686_27_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram554_run32 0 0 1 10 (123625665385154) true).map Grid.toRows)
private def box27686_27_gram554_right : Option (Grid 12) := box27686_27_gram554_rightRows.map Grid.ofRows
private theorem box27686_27_gram554_right_eq : splitChild? row27686Orientation.signs box27686_27_gram554_run32 0 0 1 10 (123625665385154) true = box27686_27_gram554_right := by decide +kernel

private def box27686_27_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram554_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a98398739573a27352739562635296a15371a341a9403210529696a561a5a675957487a396a392a3a9839573a27352732173a6536352763275a154a1a471a3716371a04121303210))).map Grid.toRows)
private def box27686_27_gram555_run0 : Option (Grid 12) := box27686_27_gram555_run0Rows.map Grid.ofRows
private theorem box27686_27_gram555_run0_eq : (box27686_27_gram554_left.bind (run row27686Orientation.signs 32 0x529696a592a3a693a98398739573a27352739562635296a15371a341a9403210529696a561a5a675957487a396a392a3a9839573a27352732173a6536352763275a154a1a471a3716371a04121303210)) = box27686_27_gram555_run0 := by decide +kernel

private def box27686_27_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram555_run0.bind (run row27686Orientation.signs 8 0x529696a592a3a693a98398739573a273))).map Grid.toRows)
private def box27686_27_gram555_run32 : Option (Grid 12) := box27686_27_gram555_run32Rows.map Grid.ofRows
private theorem box27686_27_gram555_run32_eq : (box27686_27_gram555_run0.bind (run row27686Orientation.signs 8 0x529696a592a3a693a98398739573a273)) = box27686_27_gram555_run32 := by decide +kernel

private theorem box27686_27_gram555_run : box27686_27_gram554_left.bind (run row27686Orientation.signs 40 0x529696a592a3a693a98398739573a27352739562635296a15371a341a9403210529696a561a5a675957487a396a392a3a9839573a27352732173a6536352763275a154a1a471a3716371a04121303210) = box27686_27_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x529696a592a3a693a98398739573a27352739562635296a15371a341a9403210529696a561a5a675957487a396a392a3a9839573a27352732173a6536352763275a154a1a471a3716371a04121303210 box27686_27_gram555_run0_eq (box27686_27_gram555_run32_eq)

def box27686_27_gram555 : Tree 12 := .close 40 0x529696a592a3a693a98398739573a27352739562635296a15371a341a9403210529696a561a5a675957487a396a392a3a9839573a27352732173a6536352763275a154a1a471a3716371a04121303210
private theorem box27686_27_gram555_checked : box27686_27_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram554_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram555_run (by decide +kernel)

private def box27686_27_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram554_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839562635296a15371a341a9403210529661a5a675957496a392a3a9839573a27352732173a65375a154a1a471a3716371a341a0413210))).map Grid.toRows)
private def box27686_27_gram556_run0 : Option (Grid 12) := box27686_27_gram556_run0Rows.map Grid.ofRows
private theorem box27686_27_gram556_run0_eq : (box27686_27_gram554_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839562635296a15371a341a9403210529661a5a675957496a392a3a9839573a27352732173a65375a154a1a471a3716371a341a0413210)) = box27686_27_gram556_run0 := by decide +kernel

private theorem box27686_27_gram556_run : box27686_27_gram554_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a9839562635296a15371a341a9403210529661a5a675957496a392a3a9839573a27352732173a65375a154a1a471a3716371a341a0413210) = box27686_27_gram556_run0 :=
  box27686_27_gram556_run0_eq

def box27686_27_gram556 : Tree 12 := .close 32 0x529696a592a3a693a9839562635296a15371a341a9403210529661a5a675957496a392a3a9839573a27352732173a65375a154a1a471a3716371a341a0413210
private theorem box27686_27_gram556_checked : box27686_27_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram554_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram556_run (by decide +kernel)

def box27686_27_gram554 : Tree 12 := .split 64 0xa6755273217363527632213032102173635221303210527321732130321021732130321021309610321061a592732173a6536352605297315031a9409740914021306320321052732173904360525371a04197314031327098408493a983527380739853954391439043a07287a175a154a18571a4718471a371537143717031 1 10 (123625665385154) box27686_27_gram555 box27686_27_gram556
private theorem box27686_27_gram554_checked : box27686_27_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram552_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram554_run box27686_27_gram554_left_eq box27686_27_gram554_right_eq box27686_27_gram555_checked box27686_27_gram556_checked

def box27686_27_gram552 : Tree 12 := .split 5 0x8493327087a3a3717031 1 7 (-90465017152872) box27686_27_gram553 box27686_27_gram554
private theorem box27686_27_gram552_checked : box27686_27_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram552_run box27686_27_gram552_left_eq box27686_27_gram552_right_eq box27686_27_gram553_checked box27686_27_gram554_checked

def box27686_27_gram550 : Tree 12 := .split 0 0x0 3 7 (-35983902748733) box27686_27_gram551 box27686_27_gram552
private theorem box27686_27_gram550_checked : box27686_27_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram549_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram550_run box27686_27_gram550_left_eq box27686_27_gram550_right_eq box27686_27_gram551_checked box27686_27_gram552_checked

private def box27686_27_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram549_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram557_run0 : Option (Grid 12) := box27686_27_gram557_run0Rows.map Grid.ofRows
private theorem box27686_27_gram557_run0_eq : (box27686_27_gram549_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram557_run0 := by decide +kernel

private theorem box27686_27_gram557_run : box27686_27_gram549_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram557_run0 :=
  box27686_27_gram557_run0_eq

private def box27686_27_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram557_run0 0 0 3 7 (-35983902748733) false).map Grid.toRows)
private def box27686_27_gram557_left : Option (Grid 12) := box27686_27_gram557_leftRows.map Grid.ofRows
private theorem box27686_27_gram557_left_eq : splitChild? row27686Orientation.signs box27686_27_gram557_run0 0 0 3 7 (-35983902748733) false = box27686_27_gram557_left := by decide +kernel

private def box27686_27_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram557_run0 0 0 3 7 (-35983902748733) true).map Grid.toRows)
private def box27686_27_gram557_right : Option (Grid 12) := box27686_27_gram557_rightRows.map Grid.ofRows
private theorem box27686_27_gram557_right_eq : splitChild? row27686Orientation.signs box27686_27_gram557_run0 0 0 3 7 (-35983902748733) true = box27686_27_gram557_right := by decide +kernel

private def box27686_27_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram557_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_27_gram558_run0 : Option (Grid 12) := box27686_27_gram558_run0Rows.map Grid.ofRows
private theorem box27686_27_gram558_run0_eq : (box27686_27_gram557_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_27_gram558_run0 := by decide +kernel

private theorem box27686_27_gram558_run : box27686_27_gram557_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_27_gram558_run0 :=
  box27686_27_gram558_run0_eq

def box27686_27_gram558 : Tree 12 := .close 2 0x31744371
private theorem box27686_27_gram558_checked : box27686_27_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram558_run (by decide +kernel)

private def box27686_27_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram557_right.bind (run row27686Orientation.signs 11 0x5273321084932173321021302173327087a3a3717031))).map Grid.toRows)
private def box27686_27_gram559_run0 : Option (Grid 12) := box27686_27_gram559_run0Rows.map Grid.ofRows
private theorem box27686_27_gram559_run0_eq : (box27686_27_gram557_right.bind (run row27686Orientation.signs 11 0x5273321084932173321021302173327087a3a3717031)) = box27686_27_gram559_run0 := by decide +kernel

private theorem box27686_27_gram559_run : box27686_27_gram557_right.bind (run row27686Orientation.signs 11 0x5273321084932173321021302173327087a3a3717031) = box27686_27_gram559_run0 :=
  box27686_27_gram559_run0_eq

private def box27686_27_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram559_run0 0 0 1 7 (-90465017152872) false).map Grid.toRows)
private def box27686_27_gram559_left : Option (Grid 12) := box27686_27_gram559_leftRows.map Grid.ofRows
private theorem box27686_27_gram559_left_eq : splitChild? row27686Orientation.signs box27686_27_gram559_run0 0 0 1 7 (-90465017152872) false = box27686_27_gram559_left := by decide +kernel

private def box27686_27_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram559_run0 0 0 1 7 (-90465017152872) true).map Grid.toRows)
private def box27686_27_gram559_right : Option (Grid 12) := box27686_27_gram559_rightRows.map Grid.ofRows
private theorem box27686_27_gram559_right_eq : splitChild? row27686Orientation.signs box27686_27_gram559_run0 0 0 1 7 (-90465017152872) true = box27686_27_gram559_right := by decide +kernel

private def box27686_27_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram559_left.bind (run row27686Orientation.signs 32 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a94097409140b398879398739573a2739273527390435471a041504150314031327098409740632087a3a07380739043605275a1a47184715471a3715371437197417031))).map Grid.toRows)
private def box27686_27_gram560_run0 : Option (Grid 12) := box27686_27_gram560_run0Rows.map Grid.ofRows
private theorem box27686_27_gram560_run0_eq : (box27686_27_gram559_left.bind (run row27686Orientation.signs 32 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a94097409140b398879398739573a2739273527390435471a041504150314031327098409740632087a3a07380739043605275a1a47184715471a3715371437197417031)) = box27686_27_gram560_run0 := by decide +kernel

private def box27686_27_gram560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram560_run0.bind (run row27686Orientation.signs 32 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a9409740))).map Grid.toRows)
private def box27686_27_gram560_run32 : Option (Grid 12) := box27686_27_gram560_run32Rows.map Grid.ofRows
private theorem box27686_27_gram560_run32_eq : (box27686_27_gram560_run0.bind (run row27686Orientation.signs 32 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a9409740)) = box27686_27_gram560_run32 := by decide +kernel

private def box27686_27_gram560_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram560_run32.bind (run row27686Orientation.signs 6 0x926595745493927397539652))).map Grid.toRows)
private def box27686_27_gram560_run64 : Option (Grid 12) := box27686_27_gram560_run64Rows.map Grid.ofRows
private theorem box27686_27_gram560_run64_eq : (box27686_27_gram560_run32.bind (run row27686Orientation.signs 6 0x926595745493927397539652)) = box27686_27_gram560_run64 := by decide +kernel

private theorem box27686_27_gram560_run : box27686_27_gram559_left.bind (run row27686Orientation.signs 70 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a94097409140b398879398739573a2739273527390435471a041504150314031327098409740632087a3a07380739043605275a1a47184715471a3715371437197417031) = box27686_27_gram560_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a94097409140b398879398739573a2739273527390435471a041504150314031327098409740632087a3a07380739043605275a1a47184715471a3715371437197417031 box27686_27_gram560_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a9409740 box27686_27_gram560_run32_eq (box27686_27_gram560_run64_eq))

def box27686_27_gram560 : Tree 12 := .close 70 0x92659574549392739753965295b6529696a5b573b7929650a9b895b6b265b573b792ba90b265b065b093b5739610b39861a5b79492a3b783987392739173a65363526052973192a0a94097409140b398879398739573a2739273527390435471a041504150314031327098409740632087a3a07380739043605275a1a47184715471a3715371437197417031
private theorem box27686_27_gram560_checked : box27686_27_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram559_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram560_run (by decide +kernel)

private def box27686_27_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram559_right.bind (run row27686Orientation.signs 32 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a94097409140213032108573527321739043a0419731503140313270984021306320321087a32173a07380739143605287a175a1a47184715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram561_run0 : Option (Grid 12) := box27686_27_gram561_run0Rows.map Grid.ofRows
private theorem box27686_27_gram561_run0_eq : (box27686_27_gram559_right.bind (run row27686Orientation.signs 32 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a94097409140213032108573527321739043a0419731503140313270984021306320321087a32173a07380739143605287a175a1a47184715471a371537143717031)) = box27686_27_gram561_run0 := by decide +kernel

private def box27686_27_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram561_run0.bind (run row27686Orientation.signs 32 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a940))).map Grid.toRows)
private def box27686_27_gram561_run32 : Option (Grid 12) := box27686_27_gram561_run32Rows.map Grid.ofRows
private theorem box27686_27_gram561_run32_eq : (box27686_27_gram561_run0.bind (run row27686Orientation.signs 32 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a940)) = box27686_27_gram561_run32 := by decide +kernel

private def box27686_27_gram561_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram561_run32.bind (run row27686Orientation.signs 13 0x6490961060a996b898b696a586a564a561a5a693956263526052))).map Grid.toRows)
private def box27686_27_gram561_run64 : Option (Grid 12) := box27686_27_gram561_run64Rows.map Grid.ofRows
private theorem box27686_27_gram561_run64_eq : (box27686_27_gram561_run32.bind (run row27686Orientation.signs 13 0x6490961060a996b898b696a586a564a561a5a693956263526052)) = box27686_27_gram561_run64 := by decide +kernel

private theorem box27686_27_gram561_run : box27686_27_gram559_right.bind (run row27686Orientation.signs 77 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a94097409140213032108573527321739043a0419731503140313270984021306320321087a32173a07380739143605287a175a1a47184715471a371537143717031) = box27686_27_gram561_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a94097409140213032108573527321739043a0419731503140313270984021306320321087a32173a07380739143605287a175a1a47184715471a371537143717031 box27686_27_gram561_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a940 box27686_27_gram561_run32_eq (box27686_27_gram561_run64_eq))

def box27686_27_gram561 : Tree 12 := .close 77 0x6490961060a996b898b696a586a564a561a5a69395626352605264a1321086b9529696a392a3a27352732173a6536352637121309610321061a5a67552732173a65360527632213032109873957392732173635295719731a94097409140213032108573527321739043a0419731503140313270984021306320321087a32173a07380739143605287a175a1a47184715471a371537143717031
private theorem box27686_27_gram561_checked : box27686_27_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram559_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram561_run (by decide +kernel)

def box27686_27_gram559 : Tree 12 := .split 11 0x5273321084932173321021302173327087a3a3717031 1 7 (-90465017152872) box27686_27_gram560 box27686_27_gram561
private theorem box27686_27_gram559_checked : box27686_27_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram557_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram559_run box27686_27_gram559_left_eq box27686_27_gram559_right_eq box27686_27_gram560_checked box27686_27_gram561_checked

def box27686_27_gram557 : Tree 12 := .split 1 0x75a1 3 7 (-35983902748733) box27686_27_gram558 box27686_27_gram559
private theorem box27686_27_gram557_checked : box27686_27_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram549_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram557_run box27686_27_gram557_left_eq box27686_27_gram557_right_eq box27686_27_gram558_checked box27686_27_gram559_checked

def box27686_27_gram549 : Tree 12 := .split 6 0x983150314031914353714371 1 10 (128656295483421) box27686_27_gram550 box27686_27_gram557
private theorem box27686_27_gram549_checked : box27686_27_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram541_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram549_run box27686_27_gram549_left_eq box27686_27_gram549_right_eq box27686_27_gram550_checked box27686_27_gram557_checked

def box27686_27_gram541 : Tree 12 := .split 0 0x0 1 7 (-99841689864211) box27686_27_gram542 box27686_27_gram549
theorem box27686_27_gram541_checked : box27686_27_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram540_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram541_run box27686_27_gram541_left_eq box27686_27_gram541_right_eq box27686_27_gram542_checked box27686_27_gram549_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
