module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26050Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26050 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26050_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26050Pattern row26050Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26050_6_start : Option (Grid 12) := box26050_6_startRows.map Grid.ofRows
private theorem box26050_6_start_eq : (some (angleStart row26050Pattern row26050Cuts (206004498580110, 206373934487043))) = box26050_6_start := by decide +kernel

private def box26050_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_start.bind (run row26050Orientation.signs 13 0x3271213032102130321054a38493a85332714390429021303210))).map Grid.toRows)
private def box26050_6_gram0_run0 : Option (Grid 12) := box26050_6_gram0_run0Rows.map Grid.ofRows
private theorem box26050_6_gram0_run0_eq : (box26050_6_start.bind (run row26050Orientation.signs 13 0x3271213032102130321054a38493a85332714390429021303210)) = box26050_6_gram0_run0 := by decide +kernel

private theorem box26050_6_gram0_run : box26050_6_start.bind (run row26050Orientation.signs 13 0x3271213032102130321054a38493a85332714390429021303210) = box26050_6_gram0_run0 :=
  box26050_6_gram0_run0_eq

private def box26050_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram0_run0 0 0 3 6 (-113219021286511) false).map Grid.toRows)
private def box26050_6_gram0_left : Option (Grid 12) := box26050_6_gram0_leftRows.map Grid.ofRows
private theorem box26050_6_gram0_left_eq : splitChild? row26050Orientation.signs box26050_6_gram0_run0 0 0 3 6 (-113219021286511) false = box26050_6_gram0_left := by decide +kernel

private def box26050_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram0_run0 0 0 3 6 (-113219021286511) true).map Grid.toRows)
private def box26050_6_gram0_right : Option (Grid 12) := box26050_6_gram0_rightRows.map Grid.ofRows
private theorem box26050_6_gram0_right_eq : splitChild? row26050Orientation.signs box26050_6_gram0_run0 0 0 3 6 (-113219021286511) true = box26050_6_gram0_right := by decide +kernel

private def box26050_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram0_left.bind (run row26050Orientation.signs 14 0x91868193619398636371619791866193978376836173872121303210))).map Grid.toRows)
private def box26050_6_gram1_run0 : Option (Grid 12) := box26050_6_gram1_run0Rows.map Grid.ofRows
private theorem box26050_6_gram1_run0_eq : (box26050_6_gram0_left.bind (run row26050Orientation.signs 14 0x91868193619398636371619791866193978376836173872121303210)) = box26050_6_gram1_run0 := by decide +kernel

private theorem box26050_6_gram1_run : box26050_6_gram0_left.bind (run row26050Orientation.signs 14 0x91868193619398636371619791866193978376836173872121303210) = box26050_6_gram1_run0 :=
  box26050_6_gram1_run0_eq

def box26050_6_gram1 : Tree 12 := .close 14 0x91868193619398636371619791866193978376836173872121303210
private theorem box26050_6_gram1_checked : box26050_6_gram1.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box26050_6_gram1_run (by decide +kernel)

private def box26050_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram0_right.bind (run row26050Orientation.signs 18 0xa8b7b372ba323210a1949280a974a27380738721749021303210b4718271327121303210))).map Grid.toRows)
private def box26050_6_gram2_run0 : Option (Grid 12) := box26050_6_gram2_run0Rows.map Grid.ofRows
private theorem box26050_6_gram2_run0_eq : (box26050_6_gram0_right.bind (run row26050Orientation.signs 18 0xa8b7b372ba323210a1949280a974a27380738721749021303210b4718271327121303210)) = box26050_6_gram2_run0 := by decide +kernel

private theorem box26050_6_gram2_run : box26050_6_gram0_right.bind (run row26050Orientation.signs 18 0xa8b7b372ba323210a1949280a974a27380738721749021303210b4718271327121303210) = box26050_6_gram2_run0 :=
  box26050_6_gram2_run0_eq

private def box26050_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram2_run0 0 0 0 6 (76313053104366) false).map Grid.toRows)
private def box26050_6_gram2_left : Option (Grid 12) := box26050_6_gram2_leftRows.map Grid.ofRows
private theorem box26050_6_gram2_left_eq : splitChild? row26050Orientation.signs box26050_6_gram2_run0 0 0 0 6 (76313053104366) false = box26050_6_gram2_left := by decide +kernel

private def box26050_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram2_run0 0 0 0 6 (76313053104366) true).map Grid.toRows)
private def box26050_6_gram2_right : Option (Grid 12) := box26050_6_gram2_rightRows.map Grid.ofRows
private theorem box26050_6_gram2_right_eq : splitChild? row26050Orientation.signs box26050_6_gram2_run0 0 0 0 6 (76313053104366) true = box26050_6_gram2_right := by decide +kernel

private def box26050_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860))).map Grid.toRows)
private def box26050_6_gram3_run0 : Option (Grid 12) := box26050_6_gram3_run0Rows.map Grid.ofRows
private theorem box26050_6_gram3_run0_eq : (box26050_6_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860)) = box26050_6_gram3_run0 := by decide +kernel

private theorem box26050_6_gram3_run : box26050_6_gram2_left.bind (run row26050Orientation.signs 4 0x9762769092809860) = box26050_6_gram3_run0 :=
  box26050_6_gram3_run0_eq

def box26050_6_gram3 : Tree 12 := .close 4 0x9762769092809860
private theorem box26050_6_gram3_checked : box26050_6_gram3.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box26050_6_gram3_run (by decide +kernel)

private theorem box26050_6_gram4_run : box26050_6_gram2_right.bind (run row26050Orientation.signs 0 0x0) = box26050_6_gram2_right :=
  run_from_zero row26050Orientation.signs 0 box26050_6_gram2_right

private def box26050_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram2_right 0 0 3 6 (-66641564686245) false).map Grid.toRows)
private def box26050_6_gram4_left : Option (Grid 12) := box26050_6_gram4_leftRows.map Grid.ofRows
private theorem box26050_6_gram4_left_eq : splitChild? row26050Orientation.signs box26050_6_gram2_right 0 0 3 6 (-66641564686245) false = box26050_6_gram4_left := by decide +kernel

private def box26050_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram2_right 0 0 3 6 (-66641564686245) true).map Grid.toRows)
private def box26050_6_gram4_right : Option (Grid 12) := box26050_6_gram4_rightRows.map Grid.ofRows
private theorem box26050_6_gram4_right_eq : splitChild? row26050Orientation.signs box26050_6_gram2_right 0 0 3 6 (-66641564686245) true = box26050_6_gram4_right := by decide +kernel

private def box26050_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram4_left.bind (run row26050Orientation.signs 2 0x61939863))).map Grid.toRows)
private def box26050_6_gram5_run0 : Option (Grid 12) := box26050_6_gram5_run0Rows.map Grid.ofRows
private theorem box26050_6_gram5_run0_eq : (box26050_6_gram4_left.bind (run row26050Orientation.signs 2 0x61939863)) = box26050_6_gram5_run0 := by decide +kernel

private theorem box26050_6_gram5_run : box26050_6_gram4_left.bind (run row26050Orientation.signs 2 0x61939863) = box26050_6_gram5_run0 :=
  box26050_6_gram5_run0_eq

private def box26050_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram5_run0 0 0 0 6 (103952875444547) false).map Grid.toRows)
private def box26050_6_gram5_left : Option (Grid 12) := box26050_6_gram5_leftRows.map Grid.ofRows
private theorem box26050_6_gram5_left_eq : splitChild? row26050Orientation.signs box26050_6_gram5_run0 0 0 0 6 (103952875444547) false = box26050_6_gram5_left := by decide +kernel

private def box26050_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram5_run0 0 0 0 6 (103952875444547) true).map Grid.toRows)
private def box26050_6_gram5_right : Option (Grid 12) := box26050_6_gram5_rightRows.map Grid.ofRows
private theorem box26050_6_gram5_right_eq : splitChild? row26050Orientation.signs box26050_6_gram5_run0 0 0 0 6 (103952875444547) true = box26050_6_gram5_right := by decide +kernel

private def box26050_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram5_left.bind (run row26050Orientation.signs 31 0x40b8b097b4a5709397838073ba92b98254a1a28182618721b490b98092806180b9a782969276a1948193b983a9839783b082762184909280618098608260))).map Grid.toRows)
private def box26050_6_gram6_run0 : Option (Grid 12) := box26050_6_gram6_run0Rows.map Grid.ofRows
private theorem box26050_6_gram6_run0_eq : (box26050_6_gram5_left.bind (run row26050Orientation.signs 31 0x40b8b097b4a5709397838073ba92b98254a1a28182618721b490b98092806180b9a782969276a1948193b983a9839783b082762184909280618098608260)) = box26050_6_gram6_run0 := by decide +kernel

private theorem box26050_6_gram6_run : box26050_6_gram5_left.bind (run row26050Orientation.signs 31 0x40b8b097b4a5709397838073ba92b98254a1a28182618721b490b98092806180b9a782969276a1948193b983a9839783b082762184909280618098608260) = box26050_6_gram6_run0 :=
  box26050_6_gram6_run0_eq

def box26050_6_gram6 : Tree 12 := .close 31 0x40b8b097b4a5709397838073ba92b98254a1a28182618721b490b98092806180b9a782969276a1948193b983a9839783b082762184909280618098608260
private theorem box26050_6_gram6_checked : box26050_6_gram6.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box26050_6_gram6_run (by decide +kernel)

private def box26050_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram5_right.bind (run row26050Orientation.signs 21 0x9280ba32b471b45132109276b185a974b983b1827490218082607430b082608282606082a07280627062))).map Grid.toRows)
private def box26050_6_gram7_run0 : Option (Grid 12) := box26050_6_gram7_run0Rows.map Grid.ofRows
private theorem box26050_6_gram7_run0_eq : (box26050_6_gram5_right.bind (run row26050Orientation.signs 21 0x9280ba32b471b45132109276b185a974b983b1827490218082607430b082608282606082a07280627062)) = box26050_6_gram7_run0 := by decide +kernel

private theorem box26050_6_gram7_run : box26050_6_gram5_right.bind (run row26050Orientation.signs 21 0x9280ba32b471b45132109276b185a974b983b1827490218082607430b082608282606082a07280627062) = box26050_6_gram7_run0 :=
  box26050_6_gram7_run0_eq

private def box26050_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram7_run0 0 0 3 6 (-89930292986378) false).map Grid.toRows)
private def box26050_6_gram7_left : Option (Grid 12) := box26050_6_gram7_leftRows.map Grid.ofRows
private theorem box26050_6_gram7_left_eq : splitChild? row26050Orientation.signs box26050_6_gram7_run0 0 0 3 6 (-89930292986378) false = box26050_6_gram7_left := by decide +kernel

private def box26050_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26050Orientation.signs box26050_6_gram7_run0 0 0 3 6 (-89930292986378) true).map Grid.toRows)
private def box26050_6_gram7_right : Option (Grid 12) := box26050_6_gram7_rightRows.map Grid.ofRows
private theorem box26050_6_gram7_right_eq : splitChild? row26050Orientation.signs box26050_6_gram7_run0 0 0 3 6 (-89930292986378) true = box26050_6_gram7_right := by decide +kernel

private def box26050_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram7_left.bind (run row26050Orientation.signs 24 0xa084a072a281408184b0a890b4908490b9802180a8b7b9a7b097a0978296a1948193a9839783986387637063ba323260))).map Grid.toRows)
private def box26050_6_gram8_run0 : Option (Grid 12) := box26050_6_gram8_run0Rows.map Grid.ofRows
private theorem box26050_6_gram8_run0_eq : (box26050_6_gram7_left.bind (run row26050Orientation.signs 24 0xa084a072a281408184b0a890b4908490b9802180a8b7b9a7b097a0978296a1948193a9839783986387637063ba323260)) = box26050_6_gram8_run0 := by decide +kernel

private theorem box26050_6_gram8_run : box26050_6_gram7_left.bind (run row26050Orientation.signs 24 0xa084a072a281408184b0a890b4908490b9802180a8b7b9a7b097a0978296a1948193a9839783986387637063ba323260) = box26050_6_gram8_run0 :=
  box26050_6_gram8_run0_eq

def box26050_6_gram8 : Tree 12 := .close 24 0xa084a072a281408184b0a890b4908490b9802180a8b7b9a7b097a0978296a1948193a9839783986387637063ba323260
private theorem box26050_6_gram8_checked : box26050_6_gram8.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box26050_6_gram8_run (by decide +kernel)

private def box26050_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram7_right.bind (run row26050Orientation.signs 32 0x321021a7a284a18484b2a2814281b45184b08490b4802180a8b7b09782969276a1b5b982b182b082ba32a281408132717621b4908490b98092802180a8b7b9a7b38782966193978398638763))).map Grid.toRows)
private def box26050_6_gram9_run0 : Option (Grid 12) := box26050_6_gram9_run0Rows.map Grid.ofRows
private theorem box26050_6_gram9_run0_eq : (box26050_6_gram7_right.bind (run row26050Orientation.signs 32 0x321021a7a284a18484b2a2814281b45184b08490b4802180a8b7b09782969276a1b5b982b182b082ba32a281408132717621b4908490b98092802180a8b7b9a7b38782966193978398638763)) = box26050_6_gram9_run0 := by decide +kernel

private def box26050_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram9_run0.bind (run row26050Orientation.signs 6 0x321021a7a284a18484b2a281))).map Grid.toRows)
private def box26050_6_gram9_run32 : Option (Grid 12) := box26050_6_gram9_run32Rows.map Grid.ofRows
private theorem box26050_6_gram9_run32_eq : (box26050_6_gram9_run0.bind (run row26050Orientation.signs 6 0x321021a7a284a18484b2a281)) = box26050_6_gram9_run32 := by decide +kernel

private theorem box26050_6_gram9_run : box26050_6_gram7_right.bind (run row26050Orientation.signs 38 0x321021a7a284a18484b2a2814281b45184b08490b4802180a8b7b09782969276a1b5b982b182b082ba32a281408132717621b4908490b98092802180a8b7b9a7b38782966193978398638763) = box26050_6_gram9_run32 :=
  run_from_eq row26050Orientation.signs 32 6 0x321021a7a284a18484b2a2814281b45184b08490b4802180a8b7b09782969276a1b5b982b182b082ba32a281408132717621b4908490b98092802180a8b7b9a7b38782966193978398638763 box26050_6_gram9_run0_eq (box26050_6_gram9_run32_eq)

def box26050_6_gram9 : Tree 12 := .close 38 0x321021a7a284a18484b2a2814281b45184b08490b4802180a8b7b09782969276a1b5b982b182b082ba32a281408132717621b4908490b98092802180a8b7b9a7b38782966193978398638763
private theorem box26050_6_gram9_checked : box26050_6_gram9.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box26050_6_gram9_run (by decide +kernel)

def box26050_6_gram7 : Tree 12 := .split 21 0x9280ba32b471b45132109276b185a974b983b1827490218082607430b082608282606082a07280627062 3 6 (-89930292986378) box26050_6_gram8 box26050_6_gram9
private theorem box26050_6_gram7_checked : box26050_6_gram7.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box26050_6_gram7_run box26050_6_gram7_left_eq box26050_6_gram7_right_eq box26050_6_gram8_checked box26050_6_gram9_checked

def box26050_6_gram5 : Tree 12 := .split 2 0x61939863 0 6 (103952875444547) box26050_6_gram6 box26050_6_gram7
private theorem box26050_6_gram5_checked : box26050_6_gram5.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box26050_6_gram5_run box26050_6_gram5_left_eq box26050_6_gram5_right_eq box26050_6_gram6_checked box26050_6_gram7_checked

private def box26050_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram4_right.bind (run row26050Orientation.signs 32 0xa0979086a084a9747093978380739863876370636082a0727481a2814081762184902180743063986098a8b78296928670939783617380739863876340818490928063988296928661839863))).map Grid.toRows)
private def box26050_6_gram10_run0 : Option (Grid 12) := box26050_6_gram10_run0Rows.map Grid.ofRows
private theorem box26050_6_gram10_run0_eq : (box26050_6_gram4_right.bind (run row26050Orientation.signs 32 0xa0979086a084a9747093978380739863876370636082a0727481a2814081762184902180743063986098a8b78296928670939783617380739863876340818490928063988296928661839863)) = box26050_6_gram10_run0 := by decide +kernel

private def box26050_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26050_6_gram10_run0.bind (run row26050Orientation.signs 6 0xa0979086a084a97470939783))).map Grid.toRows)
private def box26050_6_gram10_run32 : Option (Grid 12) := box26050_6_gram10_run32Rows.map Grid.ofRows
private theorem box26050_6_gram10_run32_eq : (box26050_6_gram10_run0.bind (run row26050Orientation.signs 6 0xa0979086a084a97470939783)) = box26050_6_gram10_run32 := by decide +kernel

private theorem box26050_6_gram10_run : box26050_6_gram4_right.bind (run row26050Orientation.signs 38 0xa0979086a084a9747093978380739863876370636082a0727481a2814081762184902180743063986098a8b78296928670939783617380739863876340818490928063988296928661839863) = box26050_6_gram10_run32 :=
  run_from_eq row26050Orientation.signs 32 6 0xa0979086a084a9747093978380739863876370636082a0727481a2814081762184902180743063986098a8b78296928670939783617380739863876340818490928063988296928661839863 box26050_6_gram10_run0_eq (box26050_6_gram10_run32_eq)

def box26050_6_gram10 : Tree 12 := .close 38 0xa0979086a084a9747093978380739863876370636082a0727481a2814081762184902180743063986098a8b78296928670939783617380739863876340818490928063988296928661839863
private theorem box26050_6_gram10_checked : box26050_6_gram10.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box26050_6_gram10_run (by decide +kernel)

def box26050_6_gram4 : Tree 12 := .split 0 0x0 3 6 (-66641564686245) box26050_6_gram5 box26050_6_gram10
private theorem box26050_6_gram4_checked : box26050_6_gram4.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box26050_6_gram4_run box26050_6_gram4_left_eq box26050_6_gram4_right_eq box26050_6_gram5_checked box26050_6_gram10_checked

def box26050_6_gram2 : Tree 12 := .split 18 0xa8b7b372ba323210a1949280a974a27380738721749021303210b4718271327121303210 0 6 (76313053104366) box26050_6_gram3 box26050_6_gram4
private theorem box26050_6_gram2_checked : box26050_6_gram2.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26050_6_gram2_run box26050_6_gram2_left_eq box26050_6_gram2_right_eq box26050_6_gram3_checked box26050_6_gram4_checked

def box26050_6_gram0 : Tree 12 := .split 13 0x3271213032102130321054a38493a85332714390429021303210 3 6 (-113219021286511) box26050_6_gram1 box26050_6_gram2
private theorem box26050_6_gram0_checked : box26050_6_gram0.checkToFrom row26050Orientation.signs (fun _ => false) box26050_6_start = true :=
  Tree.checkToFrom_split_eq box26050_6_gram0_run box26050_6_gram0_left_eq box26050_6_gram0_right_eq box26050_6_gram1_checked box26050_6_gram2_checked

def box26050_6 : CoherenceTree 12 := .box box26050_6_gram0

theorem box26050_6_checked : box26050_6.withAngles row26050Pattern row26050Orientation.signs row26050Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26050Pattern) (s := row26050Orientation.signs) (cuts := row26050Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26050_6_gram0)
    box26050_6_start_eq box26050_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
