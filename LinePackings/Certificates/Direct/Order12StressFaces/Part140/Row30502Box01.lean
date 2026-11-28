module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30502_1_start : Option (Grid 12) := box30502_1_startRows.map Grid.ofRows
private theorem box30502_1_start_eq : (some (angleStart row30502Pattern row30502Cuts (204157319045446, 204526754952379))) = box30502_1_start := by decide +kernel

private def box30502_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_start.bind (run row30502Orientation.signs 8 0x852050868520508685b2b68250612160))).map Grid.toRows)
private def box30502_1_gram0_run0 : Option (Grid 12) := box30502_1_gram0_run0Rows.map Grid.ofRows
private theorem box30502_1_gram0_run0_eq : (box30502_1_start.bind (run row30502Orientation.signs 8 0x852050868520508685b2b68250612160)) = box30502_1_gram0_run0 := by decide +kernel

private theorem box30502_1_gram0_run : box30502_1_start.bind (run row30502Orientation.signs 8 0x852050868520508685b2b68250612160) = box30502_1_gram0_run0 :=
  box30502_1_gram0_run0_eq

private def box30502_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram0_run0 0 0 2 3 (109603744591009) false).map Grid.toRows)
private def box30502_1_gram0_left : Option (Grid 12) := box30502_1_gram0_leftRows.map Grid.ofRows
private theorem box30502_1_gram0_left_eq : splitChild? row30502Orientation.signs box30502_1_gram0_run0 0 0 2 3 (109603744591009) false = box30502_1_gram0_left := by decide +kernel

private def box30502_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram0_run0 0 0 2 3 (109603744591009) true).map Grid.toRows)
private def box30502_1_gram0_right : Option (Grid 12) := box30502_1_gram0_rightRows.map Grid.ofRows
private theorem box30502_1_gram0_right_eq : splitChild? row30502Orientation.signs box30502_1_gram0_run0 0 0 2 3 (109603744591009) true = box30502_1_gram0_right := by decide +kernel

private theorem box30502_1_gram1_run : box30502_1_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_1_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_1_gram0_left

private def box30502_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram0_left 0 0 0 5 (154146452389279) false).map Grid.toRows)
private def box30502_1_gram1_left : Option (Grid 12) := box30502_1_gram1_leftRows.map Grid.ofRows
private theorem box30502_1_gram1_left_eq : splitChild? row30502Orientation.signs box30502_1_gram0_left 0 0 0 5 (154146452389279) false = box30502_1_gram1_left := by decide +kernel

private def box30502_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram0_left 0 0 0 5 (154146452389279) true).map Grid.toRows)
private def box30502_1_gram1_right : Option (Grid 12) := box30502_1_gram1_rightRows.map Grid.ofRows
private theorem box30502_1_gram1_right_eq : splitChild? row30502Orientation.signs box30502_1_gram0_left 0 0 0 5 (154146452389279) true = box30502_1_gram1_right := by decide +kernel

private def box30502_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram1_left.bind (run row30502Orientation.signs 20 0xb08282b1b05121808160508681b5b185b182b16260528560816021505086b6858165806260528560))).map Grid.toRows)
private def box30502_1_gram2_run0 : Option (Grid 12) := box30502_1_gram2_run0Rows.map Grid.ofRows
private theorem box30502_1_gram2_run0_eq : (box30502_1_gram1_left.bind (run row30502Orientation.signs 20 0xb08282b1b05121808160508681b5b185b182b16260528560816021505086b6858165806260528560)) = box30502_1_gram2_run0 := by decide +kernel

private theorem box30502_1_gram2_run : box30502_1_gram1_left.bind (run row30502Orientation.signs 20 0xb08282b1b05121808160508681b5b185b182b16260528560816021505086b6858165806260528560) = box30502_1_gram2_run0 :=
  box30502_1_gram2_run0_eq

def box30502_1_gram2 : Tree 12 := .close 20 0xb08282b1b05121808160508681b5b185b182b16260528560816021505086b6858165806260528560
private theorem box30502_1_gram2_checked : box30502_1_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30502_1_gram2_run (by decide +kernel)

private def box30502_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram1_right.bind (run row30502Orientation.signs 3 0x216060522150))).map Grid.toRows)
private def box30502_1_gram3_run0 : Option (Grid 12) := box30502_1_gram3_run0Rows.map Grid.ofRows
private theorem box30502_1_gram3_run0_eq : (box30502_1_gram1_right.bind (run row30502Orientation.signs 3 0x216060522150)) = box30502_1_gram3_run0 := by decide +kernel

private theorem box30502_1_gram3_run : box30502_1_gram1_right.bind (run row30502Orientation.signs 3 0x216060522150) = box30502_1_gram3_run0 :=
  box30502_1_gram3_run0_eq

private def box30502_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram3_run0 0 0 2 3 (62142239410324) false).map Grid.toRows)
private def box30502_1_gram3_left : Option (Grid 12) := box30502_1_gram3_leftRows.map Grid.ofRows
private theorem box30502_1_gram3_left_eq : splitChild? row30502Orientation.signs box30502_1_gram3_run0 0 0 2 3 (62142239410324) false = box30502_1_gram3_left := by decide +kernel

private def box30502_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram3_run0 0 0 2 3 (62142239410324) true).map Grid.toRows)
private def box30502_1_gram3_right : Option (Grid 12) := box30502_1_gram3_rightRows.map Grid.ofRows
private theorem box30502_1_gram3_right_eq : splitChild? row30502Orientation.signs box30502_1_gram3_run0 0 0 2 3 (62142239410324) true = box30502_1_gram3_right := by decide +kernel

private def box30502_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram3_left.bind (run row30502Orientation.signs 32 0xb61061b860b8b08680738761b061b680816071607620b120b61081b5617580738732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032))).map Grid.toRows)
private def box30502_1_gram4_run0 : Option (Grid 12) := box30502_1_gram4_run0Rows.map Grid.ofRows
private theorem box30502_1_gram4_run0_eq : (box30502_1_gram3_left.bind (run row30502Orientation.signs 32 0xb61061b860b8b08680738761b061b680816071607620b120b61081b5617580738732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032)) = box30502_1_gram4_run0 := by decide +kernel

private def box30502_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram4_run0.bind (run row30502Orientation.signs 5 0xb61061b860b8b0868073))).map Grid.toRows)
private def box30502_1_gram4_run32 : Option (Grid 12) := box30502_1_gram4_run32Rows.map Grid.ofRows
private theorem box30502_1_gram4_run32_eq : (box30502_1_gram4_run0.bind (run row30502Orientation.signs 5 0xb61061b860b8b0868073)) = box30502_1_gram4_run32 := by decide +kernel

private theorem box30502_1_gram4_run : box30502_1_gram3_left.bind (run row30502Orientation.signs 37 0xb61061b860b8b08680738761b061b680816071607620b120b61081b5617580738732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032) = box30502_1_gram4_run32 :=
  run_from_eq row30502Orientation.signs 32 5 0xb61061b860b8b08680738761b061b680816071607620b120b61081b5617580738732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032 box30502_1_gram4_run0_eq (box30502_1_gram4_run32_eq)

def box30502_1_gram4 : Tree 12 := .close 37 0xb61061b860b8b08680738761b061b680816071607620b120b61081b5617580738732b0327032b05132708170b16071607620b6107682b3828732b132b032703232708720b083b3827032
private theorem box30502_1_gram4_checked : box30502_1_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30502_1_gram4_run (by decide +kernel)

private theorem box30502_1_gram5_run : box30502_1_gram3_right.bind (run row30502Orientation.signs 0 0x0) = box30502_1_gram3_right :=
  run_from_zero row30502Orientation.signs 0 box30502_1_gram3_right

private def box30502_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram3_right 0 0 0 5 (179336603670829) false).map Grid.toRows)
private def box30502_1_gram5_left : Option (Grid 12) := box30502_1_gram5_leftRows.map Grid.ofRows
private theorem box30502_1_gram5_left_eq : splitChild? row30502Orientation.signs box30502_1_gram3_right 0 0 0 5 (179336603670829) false = box30502_1_gram5_left := by decide +kernel

private def box30502_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram3_right 0 0 0 5 (179336603670829) true).map Grid.toRows)
private def box30502_1_gram5_right : Option (Grid 12) := box30502_1_gram5_rightRows.map Grid.ofRows
private theorem box30502_1_gram5_right_eq : splitChild? row30502Orientation.signs box30502_1_gram3_right 0 0 0 5 (179336603670829) true = box30502_1_gram5_right := by decide +kernel

private def box30502_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram5_left.bind (run row30502Orientation.signs 32 0x608363b280b2b382b6816381b281b051b3216321618021808160b3203120b61021b8b68581b2b182b08261528560826081602160b086b685b0658152605285602150))).map Grid.toRows)
private def box30502_1_gram6_run0 : Option (Grid 12) := box30502_1_gram6_run0Rows.map Grid.ofRows
private theorem box30502_1_gram6_run0_eq : (box30502_1_gram5_left.bind (run row30502Orientation.signs 32 0x608363b280b2b382b6816381b281b051b3216321618021808160b3203120b61021b8b68581b2b182b08261528560826081602160b086b685b0658152605285602150)) = box30502_1_gram6_run0 := by decide +kernel

private def box30502_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram6_run0.bind (run row30502Orientation.signs 1 0x6083))).map Grid.toRows)
private def box30502_1_gram6_run32 : Option (Grid 12) := box30502_1_gram6_run32Rows.map Grid.ofRows
private theorem box30502_1_gram6_run32_eq : (box30502_1_gram6_run0.bind (run row30502Orientation.signs 1 0x6083)) = box30502_1_gram6_run32 := by decide +kernel

private theorem box30502_1_gram6_run : box30502_1_gram5_left.bind (run row30502Orientation.signs 33 0x608363b280b2b382b6816381b281b051b3216321618021808160b3203120b61021b8b68581b2b182b08261528560826081602160b086b685b0658152605285602150) = box30502_1_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 1 0x608363b280b2b382b6816381b281b051b3216321618021808160b3203120b61021b8b68581b2b182b08261528560826081602160b086b685b0658152605285602150 box30502_1_gram6_run0_eq (box30502_1_gram6_run32_eq)

def box30502_1_gram6 : Tree 12 := .close 33 0x608363b280b2b382b6816381b281b051b3216321618021808160b3203120b61021b8b68581b2b182b08261528560826081602160b086b685b0658152605285602150
private theorem box30502_1_gram6_checked : box30502_1_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box30502_1_gram6_run (by decide +kernel)

private def box30502_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram5_right.bind (run row30502Orientation.signs 26 0xb08380b2b382b082b06182b0b680b160b32061b5b265b182b061b621b680b05181b2b1828160812081b5b082b1528152b0522150))).map Grid.toRows)
private def box30502_1_gram7_run0 : Option (Grid 12) := box30502_1_gram7_run0Rows.map Grid.ofRows
private theorem box30502_1_gram7_run0_eq : (box30502_1_gram5_right.bind (run row30502Orientation.signs 26 0xb08380b2b382b082b06182b0b680b160b32061b5b265b182b061b621b680b05181b2b1828160812081b5b082b1528152b0522150)) = box30502_1_gram7_run0 := by decide +kernel

private theorem box30502_1_gram7_run : box30502_1_gram5_right.bind (run row30502Orientation.signs 26 0xb08380b2b382b082b06182b0b680b160b32061b5b265b182b061b621b680b05181b2b1828160812081b5b082b1528152b0522150) = box30502_1_gram7_run0 :=
  box30502_1_gram7_run0_eq

def box30502_1_gram7 : Tree 12 := .close 26 0xb08380b2b382b082b06182b0b680b160b32061b5b265b182b061b621b680b05181b2b1828160812081b5b082b1528152b0522150
private theorem box30502_1_gram7_checked : box30502_1_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box30502_1_gram7_run (by decide +kernel)

def box30502_1_gram5 : Tree 12 := .split 0 0x0 0 5 (179336603670829) box30502_1_gram6 box30502_1_gram7
private theorem box30502_1_gram5_checked : box30502_1_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box30502_1_gram5_run box30502_1_gram5_left_eq box30502_1_gram5_right_eq box30502_1_gram6_checked box30502_1_gram7_checked

def box30502_1_gram3 : Tree 12 := .split 3 0x216060522150 2 3 (62142239410324) box30502_1_gram4 box30502_1_gram5
private theorem box30502_1_gram3_checked : box30502_1_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_1_gram3_run box30502_1_gram3_left_eq box30502_1_gram3_right_eq box30502_1_gram4_checked box30502_1_gram5_checked

def box30502_1_gram1 : Tree 12 := .split 0 0x0 0 5 (154146452389279) box30502_1_gram2 box30502_1_gram3
private theorem box30502_1_gram1_checked : box30502_1_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_1_gram1_run box30502_1_gram1_left_eq box30502_1_gram1_right_eq box30502_1_gram2_checked box30502_1_gram3_checked

private def box30502_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram0_right.bind (run row30502Orientation.signs 2 0x81303120))).map Grid.toRows)
private def box30502_1_gram8_run0 : Option (Grid 12) := box30502_1_gram8_run0Rows.map Grid.ofRows
private theorem box30502_1_gram8_run0_eq : (box30502_1_gram0_right.bind (run row30502Orientation.signs 2 0x81303120)) = box30502_1_gram8_run0 := by decide +kernel

private theorem box30502_1_gram8_run : box30502_1_gram0_right.bind (run row30502Orientation.signs 2 0x81303120) = box30502_1_gram8_run0 :=
  box30502_1_gram8_run0_eq

private def box30502_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram8_run0 0 0 0 5 (154146452389279) false).map Grid.toRows)
private def box30502_1_gram8_left : Option (Grid 12) := box30502_1_gram8_leftRows.map Grid.ofRows
private theorem box30502_1_gram8_left_eq : splitChild? row30502Orientation.signs box30502_1_gram8_run0 0 0 0 5 (154146452389279) false = box30502_1_gram8_left := by decide +kernel

private def box30502_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram8_run0 0 0 0 5 (154146452389279) true).map Grid.toRows)
private def box30502_1_gram8_right : Option (Grid 12) := box30502_1_gram8_rightRows.map Grid.ofRows
private theorem box30502_1_gram8_right_eq : splitChild? row30502Orientation.signs box30502_1_gram8_run0 0 0 0 5 (154146452389279) true = box30502_1_gram8_right := by decide +kernel

private def box30502_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram8_left.bind (run row30502Orientation.signs 20 0xb082b281b05150212180821021b881b5b185b182b1628560816021505086b6858165806260528560))).map Grid.toRows)
private def box30502_1_gram9_run0 : Option (Grid 12) := box30502_1_gram9_run0Rows.map Grid.ofRows
private theorem box30502_1_gram9_run0_eq : (box30502_1_gram8_left.bind (run row30502Orientation.signs 20 0xb082b281b05150212180821021b881b5b185b182b1628560816021505086b6858165806260528560)) = box30502_1_gram9_run0 := by decide +kernel

private theorem box30502_1_gram9_run : box30502_1_gram8_left.bind (run row30502Orientation.signs 20 0xb082b281b05150212180821021b881b5b185b182b1628560816021505086b6858165806260528560) = box30502_1_gram9_run0 :=
  box30502_1_gram9_run0_eq

def box30502_1_gram9 : Tree 12 := .close 20 0xb082b281b05150212180821021b881b5b185b182b1628560816021505086b6858165806260528560
private theorem box30502_1_gram9_checked : box30502_1_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box30502_1_gram9_run (by decide +kernel)

private def box30502_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram8_right.bind (run row30502Orientation.signs 4 0x8160812060522150))).map Grid.toRows)
private def box30502_1_gram10_run0 : Option (Grid 12) := box30502_1_gram10_run0Rows.map Grid.ofRows
private theorem box30502_1_gram10_run0_eq : (box30502_1_gram8_right.bind (run row30502Orientation.signs 4 0x8160812060522150)) = box30502_1_gram10_run0 := by decide +kernel

private theorem box30502_1_gram10_run : box30502_1_gram8_right.bind (run row30502Orientation.signs 4 0x8160812060522150) = box30502_1_gram10_run0 :=
  box30502_1_gram10_run0_eq

private def box30502_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram10_run0 0 0 2 3 (157065249771694) false).map Grid.toRows)
private def box30502_1_gram10_left : Option (Grid 12) := box30502_1_gram10_leftRows.map Grid.ofRows
private theorem box30502_1_gram10_left_eq : splitChild? row30502Orientation.signs box30502_1_gram10_run0 0 0 2 3 (157065249771694) false = box30502_1_gram10_left := by decide +kernel

private def box30502_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram10_run0 0 0 2 3 (157065249771694) true).map Grid.toRows)
private def box30502_1_gram10_right : Option (Grid 12) := box30502_1_gram10_rightRows.map Grid.ofRows
private theorem box30502_1_gram10_right_eq : splitChild? row30502Orientation.signs box30502_1_gram10_run0 0 0 2 3 (157065249771694) true = box30502_1_gram10_right := by decide +kernel

private theorem box30502_1_gram11_run : box30502_1_gram10_left.bind (run row30502Orientation.signs 0 0x0) = box30502_1_gram10_left :=
  run_from_zero row30502Orientation.signs 0 box30502_1_gram10_left

private def box30502_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram10_left 0 0 0 5 (179336603670829) false).map Grid.toRows)
private def box30502_1_gram11_left : Option (Grid 12) := box30502_1_gram11_leftRows.map Grid.ofRows
private theorem box30502_1_gram11_left_eq : splitChild? row30502Orientation.signs box30502_1_gram10_left 0 0 0 5 (179336603670829) false = box30502_1_gram11_left := by decide +kernel

private def box30502_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_1_gram10_left 0 0 0 5 (179336603670829) true).map Grid.toRows)
private def box30502_1_gram11_right : Option (Grid 12) := box30502_1_gram11_rightRows.map Grid.ofRows
private theorem box30502_1_gram11_right_eq : splitChild? row30502Orientation.signs box30502_1_gram10_left 0 0 0 5 (179336603670829) true = box30502_1_gram11_right := by decide +kernel

private def box30502_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram11_left.bind (run row30502Orientation.signs 27 0xb2812180816021b880939083986381b280b2b182b08290526381b281b051618021808160316021606320925381b2b182605221505320))).map Grid.toRows)
private def box30502_1_gram12_run0 : Option (Grid 12) := box30502_1_gram12_run0Rows.map Grid.ofRows
private theorem box30502_1_gram12_run0_eq : (box30502_1_gram11_left.bind (run row30502Orientation.signs 27 0xb2812180816021b880939083986381b280b2b182b08290526381b281b051618021808160316021606320925381b2b182605221505320)) = box30502_1_gram12_run0 := by decide +kernel

private theorem box30502_1_gram12_run : box30502_1_gram11_left.bind (run row30502Orientation.signs 27 0xb2812180816021b880939083986381b280b2b182b08290526381b281b051618021808160316021606320925381b2b182605221505320) = box30502_1_gram12_run0 :=
  box30502_1_gram12_run0_eq

def box30502_1_gram12 : Tree 12 := .close 27 0xb2812180816021b880939083986381b280b2b182b08290526381b281b051618021808160316021606320925381b2b182605221505320
private theorem box30502_1_gram12_checked : box30502_1_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_1_gram12_run (by decide +kernel)

private def box30502_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram11_right.bind (run row30502Orientation.signs 27 0x1096908380b2b061b6806180b1609086b265986381b2b1826381b061b621b68061803120b0512160632081b2b182b082b05260522150))).map Grid.toRows)
private def box30502_1_gram13_run0 : Option (Grid 12) := box30502_1_gram13_run0Rows.map Grid.ofRows
private theorem box30502_1_gram13_run0_eq : (box30502_1_gram11_right.bind (run row30502Orientation.signs 27 0x1096908380b2b061b6806180b1609086b265986381b2b1826381b061b621b68061803120b0512160632081b2b182b082b05260522150)) = box30502_1_gram13_run0 := by decide +kernel

private theorem box30502_1_gram13_run : box30502_1_gram11_right.bind (run row30502Orientation.signs 27 0x1096908380b2b061b6806180b1609086b265986381b2b1826381b061b621b68061803120b0512160632081b2b182b082b05260522150) = box30502_1_gram13_run0 :=
  box30502_1_gram13_run0_eq

def box30502_1_gram13 : Tree 12 := .close 27 0x1096908380b2b061b6806180b1609086b265986381b2b1826381b061b621b68061803120b0512160632081b2b182b082b05260522150
private theorem box30502_1_gram13_checked : box30502_1_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box30502_1_gram13_run (by decide +kernel)

def box30502_1_gram11 : Tree 12 := .split 0 0x0 0 5 (179336603670829) box30502_1_gram12 box30502_1_gram13
private theorem box30502_1_gram11_checked : box30502_1_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_1_gram11_run box30502_1_gram11_left_eq box30502_1_gram11_right_eq box30502_1_gram12_checked box30502_1_gram13_checked

private def box30502_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram10_right.bind (run row30502Orientation.signs 32 0xb681b631b3216321b680618021808160312021b881b5b295829380939063b153b6928592b3925392b982b18290727032b05132609230532032b96398908681b5b2959273b163b392b982b3829832923131606320))).map Grid.toRows)
private def box30502_1_gram14_run0 : Option (Grid 12) := box30502_1_gram14_run0Rows.map Grid.ofRows
private theorem box30502_1_gram14_run0_eq : (box30502_1_gram10_right.bind (run row30502Orientation.signs 32 0xb681b631b3216321b680618021808160312021b881b5b295829380939063b153b6928592b3925392b982b18290727032b05132609230532032b96398908681b5b2959273b163b392b982b3829832923131606320)) = box30502_1_gram14_run0 := by decide +kernel

private def box30502_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_1_gram14_run0.bind (run row30502Orientation.signs 10 0xb681b631b3216321b680618021808160312021b8))).map Grid.toRows)
private def box30502_1_gram14_run32 : Option (Grid 12) := box30502_1_gram14_run32Rows.map Grid.ofRows
private theorem box30502_1_gram14_run32_eq : (box30502_1_gram14_run0.bind (run row30502Orientation.signs 10 0xb681b631b3216321b680618021808160312021b8)) = box30502_1_gram14_run32 := by decide +kernel

private theorem box30502_1_gram14_run : box30502_1_gram10_right.bind (run row30502Orientation.signs 42 0xb681b631b3216321b680618021808160312021b881b5b295829380939063b153b6928592b3925392b982b18290727032b05132609230532032b96398908681b5b2959273b163b392b982b3829832923131606320) = box30502_1_gram14_run32 :=
  run_from_eq row30502Orientation.signs 32 10 0xb681b631b3216321b680618021808160312021b881b5b295829380939063b153b6928592b3925392b982b18290727032b05132609230532032b96398908681b5b2959273b163b392b982b3829832923131606320 box30502_1_gram14_run0_eq (box30502_1_gram14_run32_eq)

def box30502_1_gram14 : Tree 12 := .close 42 0xb681b631b3216321b680618021808160312021b881b5b295829380939063b153b6928592b3925392b982b18290727032b05132609230532032b96398908681b5b2959273b163b392b982b3829832923131606320
private theorem box30502_1_gram14_checked : box30502_1_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_1_gram14_run (by decide +kernel)

def box30502_1_gram10 : Tree 12 := .split 4 0x8160812060522150 2 3 (157065249771694) box30502_1_gram11 box30502_1_gram14
private theorem box30502_1_gram10_checked : box30502_1_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box30502_1_gram10_run box30502_1_gram10_left_eq box30502_1_gram10_right_eq box30502_1_gram11_checked box30502_1_gram14_checked

def box30502_1_gram8 : Tree 12 := .split 2 0x81303120 0 5 (154146452389279) box30502_1_gram9 box30502_1_gram10
private theorem box30502_1_gram8_checked : box30502_1_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_1_gram8_run box30502_1_gram8_left_eq box30502_1_gram8_right_eq box30502_1_gram9_checked box30502_1_gram10_checked

def box30502_1_gram0 : Tree 12 := .split 8 0x852050868520508685b2b68250612160 2 3 (109603744591009) box30502_1_gram1 box30502_1_gram8
private theorem box30502_1_gram0_checked : box30502_1_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_1_start = true :=
  Tree.checkToFrom_split_eq box30502_1_gram0_run box30502_1_gram0_left_eq box30502_1_gram0_right_eq box30502_1_gram1_checked box30502_1_gram8_checked

def box30502_1 : CoherenceTree 12 := .box box30502_1_gram0

theorem box30502_1_checked : box30502_1.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30502_1_gram0)
    box30502_1_start_eq box30502_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
