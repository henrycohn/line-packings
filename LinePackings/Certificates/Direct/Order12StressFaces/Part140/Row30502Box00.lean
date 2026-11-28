module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30502_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30502_0_start : Option (Grid 12) := box30502_0_startRows.map Grid.ofRows
private theorem box30502_0_start_eq : (some (angleStart row30502Pattern row30502Cuts (203787883138514, 204157319045446))) = box30502_0_start := by decide +kernel

private def box30502_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_start.bind (run row30502Orientation.signs 10 0x50867692852050869276852085b2b68250612160))).map Grid.toRows)
private def box30502_0_gram0_run0 : Option (Grid 12) := box30502_0_gram0_run0Rows.map Grid.ofRows
private theorem box30502_0_gram0_run0_eq : (box30502_0_start.bind (run row30502Orientation.signs 10 0x50867692852050869276852085b2b68250612160)) = box30502_0_gram0_run0 := by decide +kernel

private theorem box30502_0_gram0_run : box30502_0_start.bind (run row30502Orientation.signs 10 0x50867692852050869276852085b2b68250612160) = box30502_0_gram0_run0 :=
  box30502_0_gram0_run0_eq

private def box30502_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram0_run0 0 0 2 3 (108883598559678) false).map Grid.toRows)
private def box30502_0_gram0_left : Option (Grid 12) := box30502_0_gram0_leftRows.map Grid.ofRows
private theorem box30502_0_gram0_left_eq : splitChild? row30502Orientation.signs box30502_0_gram0_run0 0 0 2 3 (108883598559678) false = box30502_0_gram0_left := by decide +kernel

private def box30502_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram0_run0 0 0 2 3 (108883598559678) true).map Grid.toRows)
private def box30502_0_gram0_right : Option (Grid 12) := box30502_0_gram0_rightRows.map Grid.ofRows
private theorem box30502_0_gram0_right_eq : splitChild? row30502Orientation.signs box30502_0_gram0_run0 0 0 2 3 (108883598559678) true = box30502_0_gram0_right := by decide +kernel

private theorem box30502_0_gram1_run : box30502_0_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_0_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_0_gram0_left

private def box30502_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram0_left 0 0 0 5 (154830905099834) false).map Grid.toRows)
private def box30502_0_gram1_left : Option (Grid 12) := box30502_0_gram1_leftRows.map Grid.ofRows
private theorem box30502_0_gram1_left_eq : splitChild? row30502Orientation.signs box30502_0_gram0_left 0 0 0 5 (154830905099834) false = box30502_0_gram1_left := by decide +kernel

private def box30502_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram0_left 0 0 0 5 (154830905099834) true).map Grid.toRows)
private def box30502_0_gram1_right : Option (Grid 12) := box30502_0_gram1_rightRows.map Grid.ofRows
private theorem box30502_0_gram1_right_eq : splitChild? row30502Orientation.signs box30502_0_gram0_left 0 0 0 5 (154830905099834) true = box30502_0_gram1_right := by decide +kernel

private def box30502_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram1_left.bind (run row30502Orientation.signs 16 0xb2812180812021b881b5b182b16285608260816021505086b685816560528560))).map Grid.toRows)
private def box30502_0_gram2_run0 : Option (Grid 12) := box30502_0_gram2_run0Rows.map Grid.ofRows
private theorem box30502_0_gram2_run0_eq : (box30502_0_gram1_left.bind (run row30502Orientation.signs 16 0xb2812180812021b881b5b182b16285608260816021505086b685816560528560)) = box30502_0_gram2_run0 := by decide +kernel

private theorem box30502_0_gram2_run : box30502_0_gram1_left.bind (run row30502Orientation.signs 16 0xb2812180812021b881b5b182b16285608260816021505086b685816560528560) = box30502_0_gram2_run0 :=
  box30502_0_gram2_run0_eq

def box30502_0_gram2 : Tree 12 := .close 16 0xb2812180812021b881b5b182b16285608260816021505086b685816560528560
private theorem box30502_0_gram2_checked : box30502_0_gram2.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30502_0_gram2_run (by decide +kernel)

private def box30502_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram1_right.bind (run row30502Orientation.signs 4 0x8160216060522150))).map Grid.toRows)
private def box30502_0_gram3_run0 : Option (Grid 12) := box30502_0_gram3_run0Rows.map Grid.ofRows
private theorem box30502_0_gram3_run0_eq : (box30502_0_gram1_right.bind (run row30502Orientation.signs 4 0x8160216060522150)) = box30502_0_gram3_run0 := by decide +kernel

private theorem box30502_0_gram3_run : box30502_0_gram1_right.bind (run row30502Orientation.signs 4 0x8160216060522150) = box30502_0_gram3_run0 :=
  box30502_0_gram3_run0_eq

private def box30502_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram3_run0 0 0 2 3 (61246738316794) false).map Grid.toRows)
private def box30502_0_gram3_left : Option (Grid 12) := box30502_0_gram3_leftRows.map Grid.ofRows
private theorem box30502_0_gram3_left_eq : splitChild? row30502Orientation.signs box30502_0_gram3_run0 0 0 2 3 (61246738316794) false = box30502_0_gram3_left := by decide +kernel

private def box30502_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram3_run0 0 0 2 3 (61246738316794) true).map Grid.toRows)
private def box30502_0_gram3_right : Option (Grid 12) := box30502_0_gram3_rightRows.map Grid.ofRows
private theorem box30502_0_gram3_right_eq : splitChild? row30502Orientation.signs box30502_0_gram3_run0 0 0 2 3 (61246738316794) true = box30502_0_gram3_right := by decide +kernel

private def box30502_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram3_left.bind (run row30502Orientation.signs 30 0x60b880738761b061b68071608120b610617580738732b0327032b051327081707160b3828732b132703232703170716087207620b08331b2b3827032))).map Grid.toRows)
private def box30502_0_gram4_run0 : Option (Grid 12) := box30502_0_gram4_run0Rows.map Grid.ofRows
private theorem box30502_0_gram4_run0_eq : (box30502_0_gram3_left.bind (run row30502Orientation.signs 30 0x60b880738761b061b68071608120b610617580738732b0327032b051327081707160b3828732b132703232703170716087207620b08331b2b3827032)) = box30502_0_gram4_run0 := by decide +kernel

private theorem box30502_0_gram4_run : box30502_0_gram3_left.bind (run row30502Orientation.signs 30 0x60b880738761b061b68071608120b610617580738732b0327032b051327081707160b3828732b132703232703170716087207620b08331b2b3827032) = box30502_0_gram4_run0 :=
  box30502_0_gram4_run0_eq

def box30502_0_gram4 : Tree 12 := .close 30 0x60b880738761b061b68071608120b610617580738732b0327032b051327081707160b3828732b132703232703170716087207620b08331b2b3827032
private theorem box30502_0_gram4_checked : box30502_0_gram4.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30502_0_gram4_run (by decide +kernel)

private theorem box30502_0_gram5_run : box30502_0_gram3_right.bind (run row30502Orientation.signs 0 0x0) = box30502_0_gram3_right :=
  run_from_zero row30502Orientation.signs 0 box30502_0_gram3_right

private def box30502_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram3_right 0 0 0 5 (179494112072640) false).map Grid.toRows)
private def box30502_0_gram5_left : Option (Grid 12) := box30502_0_gram5_leftRows.map Grid.ofRows
private theorem box30502_0_gram5_left_eq : splitChild? row30502Orientation.signs box30502_0_gram3_right 0 0 0 5 (179494112072640) false = box30502_0_gram5_left := by decide +kernel

private def box30502_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram3_right 0 0 0 5 (179494112072640) true).map Grid.toRows)
private def box30502_0_gram5_right : Option (Grid 12) := box30502_0_gram5_rightRows.map Grid.ofRows
private theorem box30502_0_gram5_right_eq : splitChild? row30502Orientation.signs box30502_0_gram3_right 0 0 0 5 (179494112072640) true = box30502_0_gram5_right := by decide +kernel

private def box30502_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram5_left.bind (run row30502Orientation.signs 32 0x106363b231b2b38231626152605282b16381b2813281b32163215021b68021808160312021b881b2b1826152b0518260b160816021606150b08681b5b685b065b18281526052b05185602150))).map Grid.toRows)
private def box30502_0_gram6_run0 : Option (Grid 12) := box30502_0_gram6_run0Rows.map Grid.ofRows
private theorem box30502_0_gram6_run0_eq : (box30502_0_gram5_left.bind (run row30502Orientation.signs 32 0x106363b231b2b38231626152605282b16381b2813281b32163215021b68021808160312021b881b2b1826152b0518260b160816021606150b08681b5b685b065b18281526052b05185602150)) = box30502_0_gram6_run0 := by decide +kernel

private def box30502_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram6_run0.bind (run row30502Orientation.signs 6 0x106363b231b2b38231626152))).map Grid.toRows)
private def box30502_0_gram6_run32 : Option (Grid 12) := box30502_0_gram6_run32Rows.map Grid.ofRows
private theorem box30502_0_gram6_run32_eq : (box30502_0_gram6_run0.bind (run row30502Orientation.signs 6 0x106363b231b2b38231626152)) = box30502_0_gram6_run32 := by decide +kernel

private theorem box30502_0_gram6_run : box30502_0_gram5_left.bind (run row30502Orientation.signs 38 0x106363b231b2b38231626152605282b16381b2813281b32163215021b68021808160312021b881b2b1826152b0518260b160816021606150b08681b5b685b065b18281526052b05185602150) = box30502_0_gram6_run32 :=
  run_from_eq row30502Orientation.signs 32 6 0x106363b231b2b38231626152605282b16381b2813281b32163215021b68021808160312021b881b2b1826152b0518260b160816021606150b08681b5b685b065b18281526052b05185602150 box30502_0_gram6_run0_eq (box30502_0_gram6_run32_eq)

def box30502_0_gram6 : Tree 12 := .close 38 0x106363b231b2b38231626152605282b16381b2813281b32163215021b68021808160312021b881b2b1826152b0518260b160816021606150b08681b5b685b065b18281526052b05185602150
private theorem box30502_0_gram6_checked : box30502_0_gram6.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30502_0_gram6_run (by decide +kernel)

private def box30502_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram5_right.bind (run row30502Orientation.signs 26 0xb32032b8b265b08380b2b382b06132b0b6806180b32081b2b051b382b182b6218160b320812081b5b082b1528152b05260522150))).map Grid.toRows)
private def box30502_0_gram7_run0 : Option (Grid 12) := box30502_0_gram7_run0Rows.map Grid.ofRows
private theorem box30502_0_gram7_run0_eq : (box30502_0_gram5_right.bind (run row30502Orientation.signs 26 0xb32032b8b265b08380b2b382b06132b0b6806180b32081b2b051b382b182b6218160b320812081b5b082b1528152b05260522150)) = box30502_0_gram7_run0 := by decide +kernel

private theorem box30502_0_gram7_run : box30502_0_gram5_right.bind (run row30502Orientation.signs 26 0xb32032b8b265b08380b2b382b06132b0b6806180b32081b2b051b382b182b6218160b320812081b5b082b1528152b05260522150) = box30502_0_gram7_run0 :=
  box30502_0_gram7_run0_eq

def box30502_0_gram7 : Tree 12 := .close 26 0xb32032b8b265b08380b2b382b06132b0b6806180b32081b2b051b382b182b6218160b320812081b5b082b1528152b05260522150
private theorem box30502_0_gram7_checked : box30502_0_gram7.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box30502_0_gram7_run (by decide +kernel)

def box30502_0_gram5 : Tree 12 := .split 0 0x0 0 5 (179494112072640) box30502_0_gram6 box30502_0_gram7
private theorem box30502_0_gram5_checked : box30502_0_gram5.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30502_0_gram5_run box30502_0_gram5_left_eq box30502_0_gram5_right_eq box30502_0_gram6_checked box30502_0_gram7_checked

def box30502_0_gram3 : Tree 12 := .split 4 0x8160216060522150 2 3 (61246738316794) box30502_0_gram4 box30502_0_gram5
private theorem box30502_0_gram3_checked : box30502_0_gram3.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30502_0_gram3_run box30502_0_gram3_left_eq box30502_0_gram3_right_eq box30502_0_gram4_checked box30502_0_gram5_checked

def box30502_0_gram1 : Tree 12 := .split 0 0x0 0 5 (154830905099834) box30502_0_gram2 box30502_0_gram3
private theorem box30502_0_gram1_checked : box30502_0_gram1.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30502_0_gram1_run box30502_0_gram1_left_eq box30502_0_gram1_right_eq box30502_0_gram2_checked box30502_0_gram3_checked

private def box30502_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram0_right.bind (run row30502Orientation.signs 2 0x81303120))).map Grid.toRows)
private def box30502_0_gram8_run0 : Option (Grid 12) := box30502_0_gram8_run0Rows.map Grid.ofRows
private theorem box30502_0_gram8_run0_eq : (box30502_0_gram0_right.bind (run row30502Orientation.signs 2 0x81303120)) = box30502_0_gram8_run0 := by decide +kernel

private theorem box30502_0_gram8_run : box30502_0_gram0_right.bind (run row30502Orientation.signs 2 0x81303120) = box30502_0_gram8_run0 :=
  box30502_0_gram8_run0_eq

private def box30502_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram8_run0 0 0 0 5 (154830905099834) false).map Grid.toRows)
private def box30502_0_gram8_left : Option (Grid 12) := box30502_0_gram8_leftRows.map Grid.ofRows
private theorem box30502_0_gram8_left_eq : splitChild? row30502Orientation.signs box30502_0_gram8_run0 0 0 0 5 (154830905099834) false = box30502_0_gram8_left := by decide +kernel

private def box30502_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram8_run0 0 0 0 5 (154830905099834) true).map Grid.toRows)
private def box30502_0_gram8_right : Option (Grid 12) := box30502_0_gram8_rightRows.map Grid.ofRows
private theorem box30502_0_gram8_right_eq : splitChild? row30502Orientation.signs box30502_0_gram8_run0 0 0 0 5 (154830905099834) true = box30502_0_gram8_right := by decide +kernel

private def box30502_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram8_left.bind (run row30502Orientation.signs 13 0xb2812180812021b881b5b1828560826081602150508680626052))).map Grid.toRows)
private def box30502_0_gram9_run0 : Option (Grid 12) := box30502_0_gram9_run0Rows.map Grid.ofRows
private theorem box30502_0_gram9_run0_eq : (box30502_0_gram8_left.bind (run row30502Orientation.signs 13 0xb2812180812021b881b5b1828560826081602150508680626052)) = box30502_0_gram9_run0 := by decide +kernel

private theorem box30502_0_gram9_run : box30502_0_gram8_left.bind (run row30502Orientation.signs 13 0xb2812180812021b881b5b1828560826081602150508680626052) = box30502_0_gram9_run0 :=
  box30502_0_gram9_run0_eq

def box30502_0_gram9 : Tree 12 := .close 13 0xb2812180812021b881b5b1828560826081602150508680626052
private theorem box30502_0_gram9_checked : box30502_0_gram9.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30502_0_gram9_run (by decide +kernel)

private def box30502_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram8_right.bind (run row30502Orientation.signs 4 0x8160812060522150))).map Grid.toRows)
private def box30502_0_gram10_run0 : Option (Grid 12) := box30502_0_gram10_run0Rows.map Grid.ofRows
private theorem box30502_0_gram10_run0_eq : (box30502_0_gram8_right.bind (run row30502Orientation.signs 4 0x8160812060522150)) = box30502_0_gram10_run0 := by decide +kernel

private theorem box30502_0_gram10_run : box30502_0_gram8_right.bind (run row30502Orientation.signs 4 0x8160812060522150) = box30502_0_gram10_run0 :=
  box30502_0_gram10_run0_eq

private def box30502_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram10_run0 0 0 2 3 (156520458802562) false).map Grid.toRows)
private def box30502_0_gram10_left : Option (Grid 12) := box30502_0_gram10_leftRows.map Grid.ofRows
private theorem box30502_0_gram10_left_eq : splitChild? row30502Orientation.signs box30502_0_gram10_run0 0 0 2 3 (156520458802562) false = box30502_0_gram10_left := by decide +kernel

private def box30502_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram10_run0 0 0 2 3 (156520458802562) true).map Grid.toRows)
private def box30502_0_gram10_right : Option (Grid 12) := box30502_0_gram10_rightRows.map Grid.ofRows
private theorem box30502_0_gram10_right_eq : splitChild? row30502Orientation.signs box30502_0_gram10_run0 0 0 2 3 (156520458802562) true = box30502_0_gram10_right := by decide +kernel

private theorem box30502_0_gram11_run : box30502_0_gram10_left.bind (run row30502Orientation.signs 0 0x0) = box30502_0_gram10_left :=
  run_from_zero row30502Orientation.signs 0 box30502_0_gram10_left

private def box30502_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram10_left 0 0 0 5 (179494112072640) false).map Grid.toRows)
private def box30502_0_gram11_left : Option (Grid 12) := box30502_0_gram11_leftRows.map Grid.ofRows
private theorem box30502_0_gram11_left_eq : splitChild? row30502Orientation.signs box30502_0_gram10_left 0 0 0 5 (179494112072640) false = box30502_0_gram11_left := by decide +kernel

private def box30502_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_0_gram10_left 0 0 0 5 (179494112072640) true).map Grid.toRows)
private def box30502_0_gram11_right : Option (Grid 12) := box30502_0_gram11_rightRows.map Grid.ofRows
private theorem box30502_0_gram11_right_eq : splitChild? row30502Orientation.signs box30502_0_gram10_left 0 0 0 5 (179494112072640) true = box30502_0_gram11_right := by decide +kernel

private def box30502_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram11_left.bind (run row30502Orientation.signs 18 0x10969083986380b2b08290526381b281b051816031606320925381b2b182605221505320))).map Grid.toRows)
private def box30502_0_gram12_run0 : Option (Grid 12) := box30502_0_gram12_run0Rows.map Grid.ofRows
private theorem box30502_0_gram12_run0_eq : (box30502_0_gram11_left.bind (run row30502Orientation.signs 18 0x10969083986380b2b08290526381b281b051816031606320925381b2b182605221505320)) = box30502_0_gram12_run0 := by decide +kernel

private theorem box30502_0_gram12_run : box30502_0_gram11_left.bind (run row30502Orientation.signs 18 0x10969083986380b2b08290526381b281b051816031606320925381b2b182605221505320) = box30502_0_gram12_run0 :=
  box30502_0_gram12_run0_eq

def box30502_0_gram12 : Tree 12 := .close 18 0x10969083986380b2b08290526381b281b051816031606320925381b2b182605221505320
private theorem box30502_0_gram12_checked : box30502_0_gram12.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box30502_0_gram12_run (by decide +kernel)

private def box30502_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram11_right.bind (run row30502Orientation.signs 32 0xb0626081b061b6806180b16081608093906381b2b182b0826381b281b061b621b68061802180316021b89086986381b2b1826381b2818061b05181606320312021b881b2b18260522150))).map Grid.toRows)
private def box30502_0_gram13_run0 : Option (Grid 12) := box30502_0_gram13_run0Rows.map Grid.ofRows
private theorem box30502_0_gram13_run0_eq : (box30502_0_gram11_right.bind (run row30502Orientation.signs 32 0xb0626081b061b6806180b16081608093906381b2b182b0826381b281b061b621b68061802180316021b89086986381b2b1826381b2818061b05181606320312021b881b2b18260522150)) = box30502_0_gram13_run0 := by decide +kernel

private def box30502_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram13_run0.bind (run row30502Orientation.signs 5 0xb0626081b061b6806180))).map Grid.toRows)
private def box30502_0_gram13_run32 : Option (Grid 12) := box30502_0_gram13_run32Rows.map Grid.ofRows
private theorem box30502_0_gram13_run32_eq : (box30502_0_gram13_run0.bind (run row30502Orientation.signs 5 0xb0626081b061b6806180)) = box30502_0_gram13_run32 := by decide +kernel

private theorem box30502_0_gram13_run : box30502_0_gram11_right.bind (run row30502Orientation.signs 37 0xb0626081b061b6806180b16081608093906381b2b182b0826381b281b061b621b68061802180316021b89086986381b2b1826381b2818061b05181606320312021b881b2b18260522150) = box30502_0_gram13_run32 :=
  run_from_eq row30502Orientation.signs 32 5 0xb0626081b061b6806180b16081608093906381b2b182b0826381b281b061b621b68061802180316021b89086986381b2b1826381b2818061b05181606320312021b881b2b18260522150 box30502_0_gram13_run0_eq (box30502_0_gram13_run32_eq)

def box30502_0_gram13 : Tree 12 := .close 37 0xb0626081b061b6806180b16081608093906381b2b182b0826381b281b061b621b68061802180316021b89086986381b2b1826381b2818061b05181606320312021b881b2b18260522150
private theorem box30502_0_gram13_checked : box30502_0_gram13.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30502_0_gram13_run (by decide +kernel)

def box30502_0_gram11 : Tree 12 := .split 0 0x0 0 5 (179494112072640) box30502_0_gram12 box30502_0_gram13
private theorem box30502_0_gram11_checked : box30502_0_gram11.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box30502_0_gram11_run box30502_0_gram11_left_eq box30502_0_gram11_right_eq box30502_0_gram12_checked box30502_0_gram13_checked

private def box30502_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram10_right.bind (run row30502Orientation.signs 32 0x63b1b681b631b680618081603120809381b2b392b982b382b182b0829072b05290527032b0513260923021b86398908681b5b2959283b163b392b982907298327032923131606320))).map Grid.toRows)
private def box30502_0_gram14_run0 : Option (Grid 12) := box30502_0_gram14_run0Rows.map Grid.ofRows
private theorem box30502_0_gram14_run0_eq : (box30502_0_gram10_right.bind (run row30502Orientation.signs 32 0x63b1b681b631b680618081603120809381b2b392b982b382b182b0829072b05290527032b0513260923021b86398908681b5b2959283b163b392b982907298327032923131606320)) = box30502_0_gram14_run0 := by decide +kernel

private def box30502_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_0_gram14_run0.bind (run row30502Orientation.signs 4 0x63b1b681b631b680))).map Grid.toRows)
private def box30502_0_gram14_run32 : Option (Grid 12) := box30502_0_gram14_run32Rows.map Grid.ofRows
private theorem box30502_0_gram14_run32_eq : (box30502_0_gram14_run0.bind (run row30502Orientation.signs 4 0x63b1b681b631b680)) = box30502_0_gram14_run32 := by decide +kernel

private theorem box30502_0_gram14_run : box30502_0_gram10_right.bind (run row30502Orientation.signs 36 0x63b1b681b631b680618081603120809381b2b392b982b382b182b0829072b05290527032b0513260923021b86398908681b5b2959283b163b392b982907298327032923131606320) = box30502_0_gram14_run32 :=
  run_from_eq row30502Orientation.signs 32 4 0x63b1b681b631b680618081603120809381b2b392b982b382b182b0829072b05290527032b0513260923021b86398908681b5b2959283b163b392b982907298327032923131606320 box30502_0_gram14_run0_eq (box30502_0_gram14_run32_eq)

def box30502_0_gram14 : Tree 12 := .close 36 0x63b1b681b631b680618081603120809381b2b392b982b382b182b0829072b05290527032b0513260923021b86398908681b5b2959283b163b392b982907298327032923131606320
private theorem box30502_0_gram14_checked : box30502_0_gram14.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box30502_0_gram14_run (by decide +kernel)

def box30502_0_gram10 : Tree 12 := .split 4 0x8160812060522150 2 3 (156520458802562) box30502_0_gram11 box30502_0_gram14
private theorem box30502_0_gram10_checked : box30502_0_gram10.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box30502_0_gram10_run box30502_0_gram10_left_eq box30502_0_gram10_right_eq box30502_0_gram11_checked box30502_0_gram14_checked

def box30502_0_gram8 : Tree 12 := .split 2 0x81303120 0 5 (154830905099834) box30502_0_gram9 box30502_0_gram10
private theorem box30502_0_gram8_checked : box30502_0_gram8.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_0_gram8_run box30502_0_gram8_left_eq box30502_0_gram8_right_eq box30502_0_gram9_checked box30502_0_gram10_checked

def box30502_0_gram0 : Tree 12 := .split 10 0x50867692852050869276852085b2b68250612160 2 3 (108883598559678) box30502_0_gram1 box30502_0_gram8
private theorem box30502_0_gram0_checked : box30502_0_gram0.checkToFrom row30502Orientation.signs (fun _ => false) box30502_0_start = true :=
  Tree.checkToFrom_split_eq box30502_0_gram0_run box30502_0_gram0_left_eq box30502_0_gram0_right_eq box30502_0_gram1_checked box30502_0_gram8_checked

def box30502_0 : CoherenceTree 12 := .box box30502_0_gram0

theorem box30502_0_checked : box30502_0.withAngles row30502Pattern row30502Orientation.signs row30502Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30502Pattern) (s := row30502Orientation.signs) (cuts := row30502Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30502_0_gram0)
    box30502_0_start_eq box30502_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
