module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30376_11_start : Option (Grid 12) := box30376_11_startRows.map Grid.ofRows
private theorem box30376_11_start_eq : (some (angleStart row30376Pattern row30376Cuts (208590549928640, 208959985835573))) = box30376_11_start := by decide +kernel

private def box30376_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_start.bind (run row30376Orientation.signs 6 0x72a870a863a76397a083a082))).map Grid.toRows)
private def box30376_11_gram0_run0 : Option (Grid 12) := box30376_11_gram0_run0Rows.map Grid.ofRows
private theorem box30376_11_gram0_run0_eq : (box30376_11_start.bind (run row30376Orientation.signs 6 0x72a870a863a76397a083a082)) = box30376_11_gram0_run0 := by decide +kernel

private theorem box30376_11_gram0_run : box30376_11_start.bind (run row30376Orientation.signs 6 0x72a870a863a76397a083a082) = box30376_11_gram0_run0 :=
  box30376_11_gram0_run0_eq

private def box30376_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram0_run0 0 0 5 6 (88443513791167) false).map Grid.toRows)
private def box30376_11_gram0_left : Option (Grid 12) := box30376_11_gram0_leftRows.map Grid.ofRows
private theorem box30376_11_gram0_left_eq : splitChild? row30376Orientation.signs box30376_11_gram0_run0 0 0 5 6 (88443513791167) false = box30376_11_gram0_left := by decide +kernel

private def box30376_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram0_run0 0 0 5 6 (88443513791167) true).map Grid.toRows)
private def box30376_11_gram0_right : Option (Grid 12) := box30376_11_gram0_rightRows.map Grid.ofRows
private theorem box30376_11_gram0_right_eq : splitChild? row30376Orientation.signs box30376_11_gram0_run0 0 0 5 6 (88443513791167) true = box30376_11_gram0_right := by decide +kernel

private def box30376_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram0_left.bind (run row30376Orientation.signs 4 0x70a3a06360825362))).map Grid.toRows)
private def box30376_11_gram1_run0 : Option (Grid 12) := box30376_11_gram1_run0Rows.map Grid.ofRows
private theorem box30376_11_gram1_run0_eq : (box30376_11_gram0_left.bind (run row30376Orientation.signs 4 0x70a3a06360825362)) = box30376_11_gram1_run0 := by decide +kernel

private theorem box30376_11_gram1_run : box30376_11_gram0_left.bind (run row30376Orientation.signs 4 0x70a3a06360825362) = box30376_11_gram1_run0 :=
  box30376_11_gram1_run0_eq

private def box30376_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram1_run0 0 0 5 6 (58062902946747) false).map Grid.toRows)
private def box30376_11_gram1_left : Option (Grid 12) := box30376_11_gram1_leftRows.map Grid.ofRows
private theorem box30376_11_gram1_left_eq : splitChild? row30376Orientation.signs box30376_11_gram1_run0 0 0 5 6 (58062902946747) false = box30376_11_gram1_left := by decide +kernel

private def box30376_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram1_run0 0 0 5 6 (58062902946747) true).map Grid.toRows)
private def box30376_11_gram1_right : Option (Grid 12) := box30376_11_gram1_rightRows.map Grid.ofRows
private theorem box30376_11_gram1_right_eq : splitChild? row30376Orientation.signs box30376_11_gram1_run0 0 0 5 6 (58062902946747) true = box30376_11_gram1_right := by decide +kernel

private def box30376_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_11_gram2_run0 : Option (Grid 12) := box30376_11_gram2_run0Rows.map Grid.ofRows
private theorem box30376_11_gram2_run0_eq : (box30376_11_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_11_gram2_run0 := by decide +kernel

private theorem box30376_11_gram2_run : box30376_11_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_11_gram2_run0 :=
  box30376_11_gram2_run0_eq

def box30376_11_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_11_gram2_checked : box30376_11_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_11_gram2_run (by decide +kernel)

private def box30376_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram1_right.bind (run row30376Orientation.signs 32 0x71b0712095b79753b0a260822150a27670a3a0638063ba536082b36295b742a772863286a27682b5b865507380639753b86275a895b7a586758653867286b2658265a563))).map Grid.toRows)
private def box30376_11_gram3_run0 : Option (Grid 12) := box30376_11_gram3_run0Rows.map Grid.ofRows
private theorem box30376_11_gram3_run0_eq : (box30376_11_gram1_right.bind (run row30376Orientation.signs 32 0x71b0712095b79753b0a260822150a27670a3a0638063ba536082b36295b742a772863286a27682b5b865507380639753b86275a895b7a586758653867286b2658265a563)) = box30376_11_gram3_run0 := by decide +kernel

private def box30376_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram3_run0.bind (run row30376Orientation.signs 2 0x71b07120))).map Grid.toRows)
private def box30376_11_gram3_run32 : Option (Grid 12) := box30376_11_gram3_run32Rows.map Grid.ofRows
private theorem box30376_11_gram3_run32_eq : (box30376_11_gram3_run0.bind (run row30376Orientation.signs 2 0x71b07120)) = box30376_11_gram3_run32 := by decide +kernel

private theorem box30376_11_gram3_run : box30376_11_gram1_right.bind (run row30376Orientation.signs 34 0x71b0712095b79753b0a260822150a27670a3a0638063ba536082b36295b742a772863286a27682b5b865507380639753b86275a895b7a586758653867286b2658265a563) = box30376_11_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 2 0x71b0712095b79753b0a260822150a27670a3a0638063ba536082b36295b742a772863286a27682b5b865507380639753b86275a895b7a586758653867286b2658265a563 box30376_11_gram3_run0_eq (box30376_11_gram3_run32_eq)

private def box30376_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram3_run32 0 0 5 6 (73253208368957) false).map Grid.toRows)
private def box30376_11_gram3_left : Option (Grid 12) := box30376_11_gram3_leftRows.map Grid.ofRows
private theorem box30376_11_gram3_left_eq : splitChild? row30376Orientation.signs box30376_11_gram3_run32 0 0 5 6 (73253208368957) false = box30376_11_gram3_left := by decide +kernel

private def box30376_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram3_run32 0 0 5 6 (73253208368957) true).map Grid.toRows)
private def box30376_11_gram3_right : Option (Grid 12) := box30376_11_gram3_rightRows.map Grid.ofRows
private theorem box30376_11_gram3_right_eq : splitChild? row30376Orientation.signs box30376_11_gram3_run32 0 0 5 6 (73253208368957) true = box30376_11_gram3_right := by decide +kernel

private def box30376_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram3_left.bind (run row30376Orientation.signs 19 0x504140ba54b7b4977586ba85b8655073a563a063975365b2b0a26082ba62b7625386b2658265))).map Grid.toRows)
private def box30376_11_gram4_run0 : Option (Grid 12) := box30376_11_gram4_run0Rows.map Grid.ofRows
private theorem box30376_11_gram4_run0_eq : (box30376_11_gram3_left.bind (run row30376Orientation.signs 19 0x504140ba54b7b4977586ba85b8655073a563a063975365b2b0a26082ba62b7625386b2658265)) = box30376_11_gram4_run0 := by decide +kernel

private theorem box30376_11_gram4_run : box30376_11_gram3_left.bind (run row30376Orientation.signs 19 0x504140ba54b7b4977586ba85b8655073a563a063975365b2b0a26082ba62b7625386b2658265) = box30376_11_gram4_run0 :=
  box30376_11_gram4_run0_eq

def box30376_11_gram4 : Tree 12 := .close 19 0x504140ba54b7b4977586ba85b8655073a563a063975365b2b0a26082ba62b7625386b2658265
private theorem box30376_11_gram4_checked : box30376_11_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box30376_11_gram4_run (by decide +kernel)

private def box30376_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram3_right.bind (run row30376Orientation.signs 32 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073a0637063a9539753b0a260824051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b26570a35073a063806370639753536250626052))).map Grid.toRows)
private def box30376_11_gram5_run0 : Option (Grid 12) := box30376_11_gram5_run0Rows.map Grid.ofRows
private theorem box30376_11_gram5_run0_eq : (box30376_11_gram3_right.bind (run row30376Orientation.signs 32 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073a0637063a9539753b0a260824051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b26570a35073a063806370639753536250626052)) = box30376_11_gram5_run0 := by decide +kernel

private def box30376_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram5_run0.bind (run row30376Orientation.signs 16 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073))).map Grid.toRows)
private def box30376_11_gram5_run32 : Option (Grid 12) := box30376_11_gram5_run32Rows.map Grid.ofRows
private theorem box30376_11_gram5_run32_eq : (box30376_11_gram5_run0.bind (run row30376Orientation.signs 16 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073)) = box30376_11_gram5_run32 := by decide +kernel

private theorem box30376_11_gram5_run : box30376_11_gram3_right.bind (run row30376Orientation.signs 48 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073a0637063a9539753b0a260824051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b26570a35073a063806370639753536250626052) = box30376_11_gram5_run32 :=
  run_from_eq row30376Orientation.signs 32 16 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073a0637063a9539753b0a260824051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b26570a35073a063806370639753536250626052 box30376_11_gram5_run0_eq (box30376_11_gram5_run32_eq)

def box30376_11_gram5 : Tree 12 := .close 48 0xa0424251405121a02130a120541042ba40bab4975497a27631a5b765a1945073a0637063a9539753b0a260824051215075a895b754b791b7b497ba86a586758653867286328682b5b865b765b26570a35073a063806370639753536250626052
private theorem box30376_11_gram5_checked : box30376_11_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box30376_11_gram5_run (by decide +kernel)

def box30376_11_gram3 : Tree 12 := .split 34 0x71b0712095b79753b0a260822150a27670a3a0638063ba536082b36295b742a772863286a27682b5b865507380639753b86275a895b7a586758653867286b2658265a563 5 6 (73253208368957) box30376_11_gram4 box30376_11_gram5
private theorem box30376_11_gram3_checked : box30376_11_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box30376_11_gram3_run box30376_11_gram3_left_eq box30376_11_gram3_right_eq box30376_11_gram4_checked box30376_11_gram5_checked

def box30376_11_gram1 : Tree 12 := .split 4 0x70a3a06360825362 5 6 (58062902946747) box30376_11_gram2 box30376_11_gram3
private theorem box30376_11_gram1_checked : box30376_11_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_11_gram1_run box30376_11_gram1_left_eq box30376_11_gram1_right_eq box30376_11_gram2_checked box30376_11_gram3_checked

private def box30376_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram0_right.bind (run row30376Orientation.signs 6 0x658353622150658350626082))).map Grid.toRows)
private def box30376_11_gram6_run0 : Option (Grid 12) := box30376_11_gram6_run0Rows.map Grid.ofRows
private theorem box30376_11_gram6_run0_eq : (box30376_11_gram0_right.bind (run row30376Orientation.signs 6 0x658353622150658350626082)) = box30376_11_gram6_run0 := by decide +kernel

private theorem box30376_11_gram6_run : box30376_11_gram0_right.bind (run row30376Orientation.signs 6 0x658353622150658350626082) = box30376_11_gram6_run0 :=
  box30376_11_gram6_run0_eq

private def box30376_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram6_run0 0 0 5 6 (115158738714634) false).map Grid.toRows)
private def box30376_11_gram6_left : Option (Grid 12) := box30376_11_gram6_leftRows.map Grid.ofRows
private theorem box30376_11_gram6_left_eq : splitChild? row30376Orientation.signs box30376_11_gram6_run0 0 0 5 6 (115158738714634) false = box30376_11_gram6_left := by decide +kernel

private def box30376_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram6_run0 0 0 5 6 (115158738714634) true).map Grid.toRows)
private def box30376_11_gram6_right : Option (Grid 12) := box30376_11_gram6_rightRows.map Grid.ofRows
private theorem box30376_11_gram6_right_eq : splitChild? row30376Orientation.signs box30376_11_gram6_run0 0 0 5 6 (115158738714634) true = box30376_11_gram6_right := by decide +kernel

private def box30376_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram6_left.bind (run row30376Orientation.signs 18 0xb47154712150a120712070a3a0636082506295b77586a276756380636082538672868265))).map Grid.toRows)
private def box30376_11_gram7_run0 : Option (Grid 12) := box30376_11_gram7_run0Rows.map Grid.ofRows
private theorem box30376_11_gram7_run0_eq : (box30376_11_gram6_left.bind (run row30376Orientation.signs 18 0xb47154712150a120712070a3a0636082506295b77586a276756380636082538672868265)) = box30376_11_gram7_run0 := by decide +kernel

private theorem box30376_11_gram7_run : box30376_11_gram6_left.bind (run row30376Orientation.signs 18 0xb47154712150a120712070a3a0636082506295b77586a276756380636082538672868265) = box30376_11_gram7_run0 :=
  box30376_11_gram7_run0_eq

private def box30376_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram7_run0 0 0 5 6 (101801126252900) false).map Grid.toRows)
private def box30376_11_gram7_left : Option (Grid 12) := box30376_11_gram7_leftRows.map Grid.ofRows
private theorem box30376_11_gram7_left_eq : splitChild? row30376Orientation.signs box30376_11_gram7_run0 0 0 5 6 (101801126252900) false = box30376_11_gram7_left := by decide +kernel

private def box30376_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_11_gram7_run0 0 0 5 6 (101801126252900) true).map Grid.toRows)
private def box30376_11_gram7_right : Option (Grid 12) := box30376_11_gram7_rightRows.map Grid.ofRows
private theorem box30376_11_gram7_right_eq : splitChild? row30376Orientation.signs box30376_11_gram7_run0 0 0 5 6 (101801126252900) true = box30376_11_gram7_right := by decide +kernel

private def box30376_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram7_left.bind (run row30376Orientation.signs 15 0x31b9b365316591a4a194a953a15295b791b7a58675865386b765a5636152))).map Grid.toRows)
private def box30376_11_gram8_run0 : Option (Grid 12) := box30376_11_gram8_run0Rows.map Grid.ofRows
private theorem box30376_11_gram8_run0_eq : (box30376_11_gram7_left.bind (run row30376Orientation.signs 15 0x31b9b365316591a4a194a953a15295b791b7a58675865386b765a5636152)) = box30376_11_gram8_run0 := by decide +kernel

private theorem box30376_11_gram8_run : box30376_11_gram7_left.bind (run row30376Orientation.signs 15 0x31b9b365316591a4a194a953a15295b791b7a58675865386b765a5636152) = box30376_11_gram8_run0 :=
  box30376_11_gram8_run0_eq

def box30376_11_gram8 : Tree 12 := .close 15 0x31b9b365316591a4a194a953a15295b791b7a58675865386b765a5636152
private theorem box30376_11_gram8_checked : box30376_11_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box30376_11_gram8_run (by decide +kernel)

private def box30376_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram7_right.bind (run row30376Orientation.signs 32 0x319696b5917595a491a4a194a953975396536153a152a942a9325471423121507120421043b995b792b742b791b742a7b49792b6a586758653867286328640a5b765b365b2658265716531652165a5639653615350626152))).map Grid.toRows)
private def box30376_11_gram9_run0 : Option (Grid 12) := box30376_11_gram9_run0Rows.map Grid.ofRows
private theorem box30376_11_gram9_run0_eq : (box30376_11_gram7_right.bind (run row30376Orientation.signs 32 0x319696b5917595a491a4a194a953975396536153a152a942a9325471423121507120421043b995b792b742b791b742a7b49792b6a586758653867286328640a5b765b365b2658265716531652165a5639653615350626152)) = box30376_11_gram9_run0 := by decide +kernel

private def box30376_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram9_run0.bind (run row30376Orientation.signs 12 0x319696b5917595a491a4a194a953975396536153a152a942))).map Grid.toRows)
private def box30376_11_gram9_run32 : Option (Grid 12) := box30376_11_gram9_run32Rows.map Grid.ofRows
private theorem box30376_11_gram9_run32_eq : (box30376_11_gram9_run0.bind (run row30376Orientation.signs 12 0x319696b5917595a491a4a194a953975396536153a152a942)) = box30376_11_gram9_run32 := by decide +kernel

private theorem box30376_11_gram9_run : box30376_11_gram7_right.bind (run row30376Orientation.signs 44 0x319696b5917595a491a4a194a953975396536153a152a942a9325471423121507120421043b995b792b742b791b742a7b49792b6a586758653867286328640a5b765b365b2658265716531652165a5639653615350626152) = box30376_11_gram9_run32 :=
  run_from_eq row30376Orientation.signs 32 12 0x319696b5917595a491a4a194a953975396536153a152a942a9325471423121507120421043b995b792b742b791b742a7b49792b6a586758653867286328640a5b765b365b2658265716531652165a5639653615350626152 box30376_11_gram9_run0_eq (box30376_11_gram9_run32_eq)

def box30376_11_gram9 : Tree 12 := .close 44 0x319696b5917595a491a4a194a953975396536153a152a942a9325471423121507120421043b995b792b742b791b742a7b49792b6a586758653867286328640a5b765b365b2658265716531652165a5639653615350626152
private theorem box30376_11_gram9_checked : box30376_11_gram9.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box30376_11_gram9_run (by decide +kernel)

def box30376_11_gram7 : Tree 12 := .split 18 0xb47154712150a120712070a3a0636082506295b77586a276756380636082538672868265 5 6 (101801126252900) box30376_11_gram8 box30376_11_gram9
private theorem box30376_11_gram7_checked : box30376_11_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box30376_11_gram7_run box30376_11_gram7_left_eq box30376_11_gram7_right_eq box30376_11_gram8_checked box30376_11_gram9_checked

private def box30376_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_11_gram6_right.bind (run row30376Orientation.signs 23 0x31b9b365b165316591a46583a163a95361536152b3615361215095b7a58653863186618581656583536250626152))).map Grid.toRows)
private def box30376_11_gram10_run0 : Option (Grid 12) := box30376_11_gram10_run0Rows.map Grid.ofRows
private theorem box30376_11_gram10_run0_eq : (box30376_11_gram6_right.bind (run row30376Orientation.signs 23 0x31b9b365b165316591a46583a163a95361536152b3615361215095b7a58653863186618581656583536250626152)) = box30376_11_gram10_run0 := by decide +kernel

private theorem box30376_11_gram10_run : box30376_11_gram6_right.bind (run row30376Orientation.signs 23 0x31b9b365b165316591a46583a163a95361536152b3615361215095b7a58653863186618581656583536250626152) = box30376_11_gram10_run0 :=
  box30376_11_gram10_run0_eq

def box30376_11_gram10 : Tree 12 := .close 23 0x31b9b365b165316591a46583a163a95361536152b3615361215095b7a58653863186618581656583536250626152
private theorem box30376_11_gram10_checked : box30376_11_gram10.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box30376_11_gram10_run (by decide +kernel)

def box30376_11_gram6 : Tree 12 := .split 6 0x658353622150658350626082 5 6 (115158738714634) box30376_11_gram7 box30376_11_gram10
private theorem box30376_11_gram6_checked : box30376_11_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_11_gram6_run box30376_11_gram6_left_eq box30376_11_gram6_right_eq box30376_11_gram7_checked box30376_11_gram10_checked

def box30376_11_gram0 : Tree 12 := .split 6 0x72a870a863a76397a083a082 5 6 (88443513791167) box30376_11_gram1 box30376_11_gram6
private theorem box30376_11_gram0_checked : box30376_11_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_11_start = true :=
  Tree.checkToFrom_split_eq box30376_11_gram0_run box30376_11_gram0_left_eq box30376_11_gram0_right_eq box30376_11_gram1_checked box30376_11_gram6_checked

def box30376_11 : CoherenceTree 12 := .box box30376_11_gram0

theorem box30376_11_checked : box30376_11.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30376_11_gram0)
    box30376_11_start_eq box30376_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
