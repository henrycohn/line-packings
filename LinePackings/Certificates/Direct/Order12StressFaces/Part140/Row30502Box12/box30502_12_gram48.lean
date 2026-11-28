module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box12.Bounds

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram46_right.bind (run row30502Orientation.signs 1 0x2160))).map Grid.toRows)
private def box30502_12_gram48_run0 : Option (Grid 12) := box30502_12_gram48_run0Rows.map Grid.ofRows
private theorem box30502_12_gram48_run0_eq : (box30502_12_gram46_right.bind (run row30502Orientation.signs 1 0x2160)) = box30502_12_gram48_run0 := by decide +kernel

private theorem box30502_12_gram48_run : box30502_12_gram46_right.bind (run row30502Orientation.signs 1 0x2160) = box30502_12_gram48_run0 :=
  box30502_12_gram48_run0_eq

private def box30502_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram48_run0 0 0 2 3 (157284396116449) false).map Grid.toRows)
private def box30502_12_gram48_left : Option (Grid 12) := box30502_12_gram48_leftRows.map Grid.ofRows
private theorem box30502_12_gram48_left_eq : splitChild? row30502Orientation.signs box30502_12_gram48_run0 0 0 2 3 (157284396116449) false = box30502_12_gram48_left := by decide +kernel

private def box30502_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram48_run0 0 0 2 3 (157284396116449) true).map Grid.toRows)
private def box30502_12_gram48_right : Option (Grid 12) := box30502_12_gram48_rightRows.map Grid.ofRows
private theorem box30502_12_gram48_right_eq : splitChild? row30502Orientation.signs box30502_12_gram48_run0 0 0 2 3 (157284396116449) true = box30502_12_gram48_right := by decide +kernel

private def box30502_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram48_left.bind (run row30502Orientation.signs 3 0x928381303120))).map Grid.toRows)
private def box30502_12_gram49_run0 : Option (Grid 12) := box30502_12_gram49_run0Rows.map Grid.ofRows
private theorem box30502_12_gram49_run0_eq : (box30502_12_gram48_left.bind (run row30502Orientation.signs 3 0x928381303120)) = box30502_12_gram49_run0 := by decide +kernel

private theorem box30502_12_gram49_run : box30502_12_gram48_left.bind (run row30502Orientation.signs 3 0x928381303120) = box30502_12_gram49_run0 :=
  box30502_12_gram49_run0_eq

private def box30502_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram49_run0 0 0 0 5 (170255231025964) false).map Grid.toRows)
private def box30502_12_gram49_left : Option (Grid 12) := box30502_12_gram49_leftRows.map Grid.ofRows
private theorem box30502_12_gram49_left_eq : splitChild? row30502Orientation.signs box30502_12_gram49_run0 0 0 0 5 (170255231025964) false = box30502_12_gram49_left := by decide +kernel

private def box30502_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram49_run0 0 0 0 5 (170255231025964) true).map Grid.toRows)
private def box30502_12_gram49_right : Option (Grid 12) := box30502_12_gram49_rightRows.map Grid.ofRows
private theorem box30502_12_gram49_right_eq : splitChild? row30502Orientation.signs box30502_12_gram49_run0 0 0 0 5 (170255231025964) true = box30502_12_gram49_right := by decide +kernel

private def box30502_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram49_left.bind (run row30502Orientation.signs 32 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160b3208093b082b051b160b1209086b16580939086b6858093b082b0518560b0869086b165b0658093b9829086b685986385602160632092539052605285205320))).map Grid.toRows)
private def box30502_12_gram50_run0 : Option (Grid 12) := box30502_12_gram50_run0Rows.map Grid.ofRows
private theorem box30502_12_gram50_run0_eq : (box30502_12_gram49_left.bind (run row30502Orientation.signs 32 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160b3208093b082b051b160b1209086b16580939086b6858093b082b0518560b0869086b165b0658093b9829086b685986385602160632092539052605285205320)) = box30502_12_gram50_run0 := by decide +kernel

private def box30502_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram50_run0.bind (run row30502Orientation.signs 32 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160))).map Grid.toRows)
private def box30502_12_gram50_run32 : Option (Grid 12) := box30502_12_gram50_run32Rows.map Grid.ofRows
private theorem box30502_12_gram50_run32_eq : (box30502_12_gram50_run0.bind (run row30502Orientation.signs 32 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160)) = box30502_12_gram50_run32 := by decide +kernel

private def box30502_12_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram50_run32.bind (run row30502Orientation.signs 12 0xb680b610809361b290b260b2b682b082b06182b0b680b280))).map Grid.toRows)
private def box30502_12_gram50_run64 : Option (Grid 12) := box30502_12_gram50_run64Rows.map Grid.ofRows
private theorem box30502_12_gram50_run64_eq : (box30502_12_gram50_run32.bind (run row30502Orientation.signs 12 0xb680b610809361b290b260b2b682b082b06182b0b680b280)) = box30502_12_gram50_run64 := by decide +kernel

private theorem box30502_12_gram50_run : box30502_12_gram49_left.bind (run row30502Orientation.signs 76 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160b3208093b082b051b160b1209086b16580939086b6858093b082b0518560b0869086b165b0658093b9829086b685986385602160632092539052605285205320) = box30502_12_gram50_run64 :=
  run_from_eq row30502Orientation.signs 32 44 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160b3208093b082b051b160b1209086b16580939086b6858093b082b0518560b0869086b165b0658093b9829086b685986385602160632092539052605285205320 box30502_12_gram50_run0_eq (run_from_eq row30502Orientation.signs 32 12 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160 box30502_12_gram50_run32_eq (box30502_12_gram50_run64_eq))

def box30502_12_gram50 : Tree 12 := .close 76 0xb680b610809361b290b260b2b682b082b06182b0b680b28061802180b1608093908398b290b280b2b982b082b93282b0b680b280b32092b681b5b295809398b29052b932b051b160b32092b6b082b932b051b6808560b160b3208093b082b051b160b1209086b16580939086b6858093b082b0518560b0869086b165b0658093b9829086b685986385602160632092539052605285205320
private theorem box30502_12_gram50_checked : box30502_12_gram50.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram50_run (by decide +kernel)

private def box30502_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram49_right.bind (run row30502Orientation.signs 4 0x2160812060522150))).map Grid.toRows)
private def box30502_12_gram51_run0 : Option (Grid 12) := box30502_12_gram51_run0Rows.map Grid.ofRows
private theorem box30502_12_gram51_run0_eq : (box30502_12_gram49_right.bind (run row30502Orientation.signs 4 0x2160812060522150)) = box30502_12_gram51_run0 := by decide +kernel

private theorem box30502_12_gram51_run : box30502_12_gram49_right.bind (run row30502Orientation.signs 4 0x2160812060522150) = box30502_12_gram51_run0 :=
  box30502_12_gram51_run0_eq

private def box30502_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram51_run0 0 0 2 3 (135501690344450) false).map Grid.toRows)
private def box30502_12_gram51_left : Option (Grid 12) := box30502_12_gram51_leftRows.map Grid.ofRows
private theorem box30502_12_gram51_left_eq : splitChild? row30502Orientation.signs box30502_12_gram51_run0 0 0 2 3 (135501690344450) false = box30502_12_gram51_left := by decide +kernel

private def box30502_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram51_run0 0 0 2 3 (135501690344450) true).map Grid.toRows)
private def box30502_12_gram51_right : Option (Grid 12) := box30502_12_gram51_rightRows.map Grid.ofRows
private theorem box30502_12_gram51_right_eq : splitChild? row30502Orientation.signs box30502_12_gram51_run0 0 0 2 3 (135501690344450) true = box30502_12_gram51_right := by decide +kernel

private theorem box30502_12_gram52_run : box30502_12_gram51_left.bind (run row30502Orientation.signs 0 0x0) = box30502_12_gram51_left :=
  run_from_zero row30502Orientation.signs 0 box30502_12_gram51_left

private def box30502_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram51_left 0 0 0 5 (189422890477302) false).map Grid.toRows)
private def box30502_12_gram52_left : Option (Grid 12) := box30502_12_gram52_leftRows.map Grid.ofRows
private theorem box30502_12_gram52_left_eq : splitChild? row30502Orientation.signs box30502_12_gram51_left 0 0 0 5 (189422890477302) false = box30502_12_gram52_left := by decide +kernel

private def box30502_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram51_left 0 0 0 5 (189422890477302) true).map Grid.toRows)
private def box30502_12_gram52_right : Option (Grid 12) := box30502_12_gram52_rightRows.map Grid.ofRows
private theorem box30502_12_gram52_right_eq : splitChild? row30502Orientation.signs box30502_12_gram51_left 0 0 0 5 (189422890477302) true = box30502_12_gram52_right := by decide +kernel

private def box30502_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram52_left.bind (run row30502Orientation.signs 32 0x4395b295b492b932b0515431b1604230b3204395b0825431b621b68043954253b05154314310b982b182816031208093615290524051216054979253605221505320))).map Grid.toRows)
private def box30502_12_gram53_run0 : Option (Grid 12) := box30502_12_gram53_run0Rows.map Grid.ofRows
private theorem box30502_12_gram53_run0_eq : (box30502_12_gram52_left.bind (run row30502Orientation.signs 32 0x4395b295b492b932b0515431b1604230b3204395b0825431b621b68043954253b05154314310b982b182816031208093615290524051216054979253605221505320)) = box30502_12_gram53_run0 := by decide +kernel

private def box30502_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram53_run0.bind (run row30502Orientation.signs 1 0x4395))).map Grid.toRows)
private def box30502_12_gram53_run32 : Option (Grid 12) := box30502_12_gram53_run32Rows.map Grid.ofRows
private theorem box30502_12_gram53_run32_eq : (box30502_12_gram53_run0.bind (run row30502Orientation.signs 1 0x4395)) = box30502_12_gram53_run32 := by decide +kernel

private theorem box30502_12_gram53_run : box30502_12_gram52_left.bind (run row30502Orientation.signs 33 0x4395b295b492b932b0515431b1604230b3204395b0825431b621b68043954253b05154314310b982b182816031208093615290524051216054979253605221505320) = box30502_12_gram53_run32 :=
  run_from_eq row30502Orientation.signs 32 1 0x4395b295b492b932b0515431b1604230b3204395b0825431b621b68043954253b05154314310b982b182816031208093615290524051216054979253605221505320 box30502_12_gram53_run0_eq (box30502_12_gram53_run32_eq)

private def box30502_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram53_run32 0 0 2 3 (124610337458451) false).map Grid.toRows)
private def box30502_12_gram53_left : Option (Grid 12) := box30502_12_gram53_leftRows.map Grid.ofRows
private theorem box30502_12_gram53_left_eq : splitChild? row30502Orientation.signs box30502_12_gram53_run32 0 0 2 3 (124610337458451) false = box30502_12_gram53_left := by decide +kernel

private def box30502_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram53_run32 0 0 2 3 (124610337458451) true).map Grid.toRows)
private def box30502_12_gram53_right : Option (Grid 12) := box30502_12_gram53_rightRows.map Grid.ofRows
private theorem box30502_12_gram53_right_eq : splitChild? row30502Orientation.signs box30502_12_gram53_run32 0 0 2 3 (124610337458451) true = box30502_12_gram53_right := by decide +kernel

private def box30502_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram53_left.bind (run row30502Orientation.signs 32 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b32074bab795b4954395b295b982b082b932b0515431b680b160b3204395b2958093986397539253b9829072b93275327032b0515431b680b160b320632053203120))).map Grid.toRows)
private def box30502_12_gram54_run0 : Option (Grid 12) := box30502_12_gram54_run0Rows.map Grid.ofRows
private theorem box30502_12_gram54_run0_eq : (box30502_12_gram53_left.bind (run row30502Orientation.signs 32 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b32074bab795b4954395b295b982b082b932b0515431b680b160b3204395b2958093986397539253b9829072b93275327032b0515431b680b160b320632053203120)) = box30502_12_gram54_run0 := by decide +kernel

private def box30502_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram54_run0.bind (run row30502Orientation.signs 32 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b320))).map Grid.toRows)
private def box30502_12_gram54_run32 : Option (Grid 12) := box30502_12_gram54_run32Rows.map Grid.ofRows
private theorem box30502_12_gram54_run32_eq : (box30502_12_gram54_run0.bind (run row30502Orientation.signs 32 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b320)) = box30502_12_gram54_run32 := by decide +kernel

private theorem box30502_12_gram54_run : box30502_12_gram53_left.bind (run row30502Orientation.signs 64 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b32074bab795b4954395b295b982b082b932b0515431b680b160b3204395b2958093986397539253b9829072b93275327032b0515431b680b160b320632053203120) = box30502_12_gram54_run32 :=
  run_from_eq row30502Orientation.signs 32 32 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b32074bab795b4954395b295b982b082b932b0515431b680b160b3204395b2958093986397539253b9829072b93275327032b0515431b680b160b320632053203120 box30502_12_gram54_run0_eq (box30502_12_gram54_run32_eq)

def box30502_12_gram54 : Tree 12 := .close 64 0x705275b9b7a9b9a7b795a9545431a5b9b9a7a597b79543954375a954b9325431b32074baa5b9a597b795b49543954375a9747453b982b932b0515431b160b32074bab795b4954395b295b982b082b932b0515431b680b160b3204395b2958093986397539253b9829072b93275327032b0515431b680b160b320632053203120
private theorem box30502_12_gram54_checked : box30502_12_gram54.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram54_run (by decide +kernel)

private def box30502_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram53_right.bind (run row30502Orientation.signs 27 0x71b9b7a9b9a791b5a97491747453b98254317160762074bab795b4954395b29597539253b982b9329832753270325431b32053203120))).map Grid.toRows)
private def box30502_12_gram55_run0 : Option (Grid 12) := box30502_12_gram55_run0Rows.map Grid.ofRows
private theorem box30502_12_gram55_run0_eq : (box30502_12_gram53_right.bind (run row30502Orientation.signs 27 0x71b9b7a9b9a791b5a97491747453b98254317160762074bab795b4954395b29597539253b982b9329832753270325431b32053203120)) = box30502_12_gram55_run0 := by decide +kernel

private theorem box30502_12_gram55_run : box30502_12_gram53_right.bind (run row30502Orientation.signs 27 0x71b9b7a9b9a791b5a97491747453b98254317160762074bab795b4954395b29597539253b982b9329832753270325431b32053203120) = box30502_12_gram55_run0 :=
  box30502_12_gram55_run0_eq

def box30502_12_gram55 : Tree 12 := .close 27 0x71b9b7a9b9a791b5a97491747453b98254317160762074bab795b4954395b29597539253b982b9329832753270325431b32053203120
private theorem box30502_12_gram55_checked : box30502_12_gram55.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram55_run (by decide +kernel)

def box30502_12_gram53 : Tree 12 := .split 33 0x4395b295b492b932b0515431b1604230b3204395b0825431b621b68043954253b05154314310b982b182816031208093615290524051216054979253605221505320 2 3 (124610337458451) box30502_12_gram54 box30502_12_gram55
private theorem box30502_12_gram53_checked : box30502_12_gram53.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram53_run box30502_12_gram53_left_eq box30502_12_gram53_right_eq box30502_12_gram54_checked box30502_12_gram55_checked

private def box30502_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram52_right.bind (run row30502Orientation.signs 10 0xb051b18281b2b182405181602160549760522150))).map Grid.toRows)
private def box30502_12_gram56_run0 : Option (Grid 12) := box30502_12_gram56_run0Rows.map Grid.ofRows
private theorem box30502_12_gram56_run0_eq : (box30502_12_gram52_right.bind (run row30502Orientation.signs 10 0xb051b18281b2b182405181602160549760522150)) = box30502_12_gram56_run0 := by decide +kernel

private theorem box30502_12_gram56_run : box30502_12_gram52_right.bind (run row30502Orientation.signs 10 0xb051b18281b2b182405181602160549760522150) = box30502_12_gram56_run0 :=
  box30502_12_gram56_run0_eq

private def box30502_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram56_run0 0 0 2 3 (124610337458451) false).map Grid.toRows)
private def box30502_12_gram56_left : Option (Grid 12) := box30502_12_gram56_leftRows.map Grid.ofRows
private theorem box30502_12_gram56_left_eq : splitChild? row30502Orientation.signs box30502_12_gram56_run0 0 0 2 3 (124610337458451) false = box30502_12_gram56_left := by decide +kernel

private def box30502_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram56_run0 0 0 2 3 (124610337458451) true).map Grid.toRows)
private def box30502_12_gram56_right : Option (Grid 12) := box30502_12_gram56_rightRows.map Grid.ofRows
private theorem box30502_12_gram56_right_eq : splitChild? row30502Orientation.signs box30502_12_gram56_run0 0 0 2 3 (124610337458451) true = box30502_12_gram56_right := by decide +kernel

private def box30502_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram56_left.bind (run row30502Orientation.signs 11 0xb39543954375b9825497975392537532703253203120))).map Grid.toRows)
private def box30502_12_gram57_run0 : Option (Grid 12) := box30502_12_gram57_run0Rows.map Grid.ofRows
private theorem box30502_12_gram57_run0_eq : (box30502_12_gram56_left.bind (run row30502Orientation.signs 11 0xb39543954375b9825497975392537532703253203120)) = box30502_12_gram57_run0 := by decide +kernel

private theorem box30502_12_gram57_run : box30502_12_gram56_left.bind (run row30502Orientation.signs 11 0xb39543954375b9825497975392537532703253203120) = box30502_12_gram57_run0 :=
  box30502_12_gram57_run0_eq

private def box30502_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram57_run0 0 0 0 5 (199006720202971) false).map Grid.toRows)
private def box30502_12_gram57_left : Option (Grid 12) := box30502_12_gram57_leftRows.map Grid.ofRows
private theorem box30502_12_gram57_left_eq : splitChild? row30502Orientation.signs box30502_12_gram57_run0 0 0 0 5 (199006720202971) false = box30502_12_gram57_left := by decide +kernel

private def box30502_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram57_run0 0 0 0 5 (199006720202971) true).map Grid.toRows)
private def box30502_12_gram57_right : Option (Grid 12) := box30502_12_gram57_rightRows.map Grid.ofRows
private theorem box30502_12_gram57_right_eq : splitChild? row30502Orientation.signs box30502_12_gram57_run0 0 0 0 5 (199006720202971) true = box30502_12_gram57_right := by decide +kernel

private def box30502_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram57_left.bind (run row30502Orientation.signs 32 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395b265b0658593809398639063b953425381b2b1829072b0515431b621b68081607160216061507620b32063203120437590759253b18260527532b05121505320))).map Grid.toRows)
private def box30502_12_gram58_run0 : Option (Grid 12) := box30502_12_gram58_run0Rows.map Grid.ofRows
private theorem box30502_12_gram58_run0_eq : (box30502_12_gram57_left.bind (run row30502Orientation.signs 32 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395b265b0658593809398639063b953425381b2b1829072b0515431b621b68081607160216061507620b32063203120437590759253b18260527532b05121505320)) = box30502_12_gram58_run0 := by decide +kernel

private def box30502_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram58_run0.bind (run row30502Orientation.signs 32 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395))).map Grid.toRows)
private def box30502_12_gram58_run32 : Option (Grid 12) := box30502_12_gram58_run32Rows.map Grid.ofRows
private theorem box30502_12_gram58_run32_eq : (box30502_12_gram58_run0.bind (run row30502Orientation.signs 32 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395)) = box30502_12_gram58_run32 := by decide +kernel

private def box30502_12_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram58_run32.bind (run row30502Orientation.signs 13 0x974174ba9186b495b76571949174b983b953975381b2b382b182))).map Grid.toRows)
private def box30502_12_gram58_run64 : Option (Grid 12) := box30502_12_gram58_run64Rows.map Grid.ofRows
private theorem box30502_12_gram58_run64_eq : (box30502_12_gram58_run32.bind (run row30502Orientation.signs 13 0x974174ba9186b495b76571949174b983b953975381b2b382b182)) = box30502_12_gram58_run64 := by decide +kernel

private theorem box30502_12_gram58_run : box30502_12_gram57_left.bind (run row30502Orientation.signs 77 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395b265b0658593809398639063b953425381b2b1829072b0515431b621b68081607160216061507620b32063203120437590759253b18260527532b05121505320) = box30502_12_gram58_run64 :=
  run_from_eq row30502Orientation.signs 32 45 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395b265b0658593809398639063b953425381b2b1829072b0515431b621b68081607160216061507620b32063203120437590759253b18260527532b05121505320 box30502_12_gram58_run0_eq (run_from_eq row30502Orientation.signs 32 13 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395 box30502_12_gram58_run32_eq (box30502_12_gram58_run64_eq))

def box30502_12_gram58 : Tree 12 := .close 77 0x974174ba9186b495b76571949174b983b953975381b2b382b18282615431b621b680b32074ba9586b3869186b795b49574954395b765b265b95381b2b492b982b182b08282614251b0515431b621b68085608160b32031204395b265b0658593809398639063b953425381b2b1829072b0515431b621b68081607160216061507620b32063203120437590759253b18260527532b05121505320
private theorem box30502_12_gram58_checked : box30502_12_gram58.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram57_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram58_run (by decide +kernel)

private def box30502_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram57_right.bind (run row30502Orientation.signs 32 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b18287618261b0515431b621b680856081607160216061507620632031209586439543758593b683986381b2b182635260527532b351543185608160615021505320))).map Grid.toRows)
private def box30502_12_gram59_run0 : Option (Grid 12) := box30502_12_gram59_run0Rows.map Grid.ofRows
private theorem box30502_12_gram59_run0_eq : (box30502_12_gram57_right.bind (run row30502Orientation.signs 32 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b18287618261b0515431b621b680856081607160216061507620632031209586439543758593b683986381b2b182635260527532b351543185608160615021505320)) = box30502_12_gram59_run0 := by decide +kernel

private def box30502_12_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram59_run0.bind (run row30502Orientation.signs 32 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b182))).map Grid.toRows)
private def box30502_12_gram59_run32 : Option (Grid 12) := box30502_12_gram59_run32Rows.map Grid.ofRows
private theorem box30502_12_gram59_run32_eq : (box30502_12_gram59_run0.bind (run row30502Orientation.signs 32 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b182)) = box30502_12_gram59_run32 := by decide +kernel

private def box30502_12_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram59_run32.bind (run row30502Orientation.signs 31 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386))).map Grid.toRows)
private def box30502_12_gram59_run64 : Option (Grid 12) := box30502_12_gram59_run64Rows.map Grid.ofRows
private theorem box30502_12_gram59_run64_eq : (box30502_12_gram59_run32.bind (run row30502Orientation.signs 31 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386)) = box30502_12_gram59_run64 := by decide +kernel

private theorem box30502_12_gram59_run : box30502_12_gram57_right.bind (run row30502Orientation.signs 95 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b18287618261b0515431b621b680856081607160216061507620632031209586439543758593b683986381b2b182635260527532b351543185608160615021505320) = box30502_12_gram59_run64 :=
  run_from_eq row30502Orientation.signs 32 63 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b18287618261b0515431b621b680856081607160216061507620632031209586439543758593b683986381b2b182635260527532b351543185608160615021505320 box30502_12_gram59_run0_eq (run_from_eq row30502Orientation.signs 32 31 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b182 box30502_12_gram59_run32_eq (box30502_12_gram59_run64_eq))

def box30502_12_gram59 : Tree 12 := .close 95 0xb743b372b4714371716074ba71bab7a9a19761b5b495749543959175b765b265a194a9549753b98282615431b621b6808160a5b9b9a7a597b9869586b386918661b5b7954395b765b265a95480739753925381b2b182873287618261b0515431b621b680856081603120a59795864395b265a97480739863975381b2b18287618261b0515431b621b680856081607160216061507620632031209586439543758593b683986381b2b182635260527532b351543185608160615021505320
private theorem box30502_12_gram59_checked : box30502_12_gram59.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram59_run (by decide +kernel)

def box30502_12_gram57 : Tree 12 := .split 11 0xb39543954375b9825497975392537532703253203120 0 5 (199006720202971) box30502_12_gram58 box30502_12_gram59
private theorem box30502_12_gram57_checked : box30502_12_gram57.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram57_run box30502_12_gram57_left_eq box30502_12_gram57_right_eq box30502_12_gram58_checked box30502_12_gram59_checked

private def box30502_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram56_right.bind (run row30502Orientation.signs 14 0xb1824395543181604310809390739753907298327532703253203120))).map Grid.toRows)
private def box30502_12_gram60_run0 : Option (Grid 12) := box30502_12_gram60_run0Rows.map Grid.ofRows
private theorem box30502_12_gram60_run0_eq : (box30502_12_gram56_right.bind (run row30502Orientation.signs 14 0xb1824395543181604310809390739753907298327532703253203120)) = box30502_12_gram60_run0 := by decide +kernel

private theorem box30502_12_gram60_run : box30502_12_gram56_right.bind (run row30502Orientation.signs 14 0xb1824395543181604310809390739753907298327532703253203120) = box30502_12_gram60_run0 :=
  box30502_12_gram60_run0_eq

private def box30502_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram60_run0 0 0 0 5 (199006720202971) false).map Grid.toRows)
private def box30502_12_gram60_left : Option (Grid 12) := box30502_12_gram60_leftRows.map Grid.ofRows
private theorem box30502_12_gram60_left_eq : splitChild? row30502Orientation.signs box30502_12_gram60_run0 0 0 0 5 (199006720202971) false = box30502_12_gram60_left := by decide +kernel

private def box30502_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram60_run0 0 0 0 5 (199006720202971) true).map Grid.toRows)
private def box30502_12_gram60_right : Option (Grid 12) := box30502_12_gram60_rightRows.map Grid.ofRows
private theorem box30502_12_gram60_right_eq : splitChild? row30502Orientation.signs box30502_12_gram60_run0 0 0 0 5 (199006720202971) true = box30502_12_gram60_right := by decide +kernel

private def box30502_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram60_left.bind (run row30502Orientation.signs 32 0x917474535431312074ba9186b795b495439581b2b982b182b93282615431816071603160216061507620b3204395b2658093907398639753925381b2635260527532b0515431b621b68021505320))).map Grid.toRows)
private def box30502_12_gram61_run0 : Option (Grid 12) := box30502_12_gram61_run0Rows.map Grid.ofRows
private theorem box30502_12_gram61_run0_eq : (box30502_12_gram60_left.bind (run row30502Orientation.signs 32 0x917474535431312074ba9186b795b495439581b2b982b182b93282615431816071603160216061507620b3204395b2658093907398639753925381b2635260527532b0515431b621b68021505320)) = box30502_12_gram61_run0 := by decide +kernel

private def box30502_12_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram61_run0.bind (run row30502Orientation.signs 7 0x917474535431312074ba9186b795))).map Grid.toRows)
private def box30502_12_gram61_run32 : Option (Grid 12) := box30502_12_gram61_run32Rows.map Grid.ofRows
private theorem box30502_12_gram61_run32_eq : (box30502_12_gram61_run0.bind (run row30502Orientation.signs 7 0x917474535431312074ba9186b795)) = box30502_12_gram61_run32 := by decide +kernel

private theorem box30502_12_gram61_run : box30502_12_gram60_left.bind (run row30502Orientation.signs 39 0x917474535431312074ba9186b795b495439581b2b982b182b93282615431816071603160216061507620b3204395b2658093907398639753925381b2635260527532b0515431b621b68021505320) = box30502_12_gram61_run32 :=
  run_from_eq row30502Orientation.signs 32 7 0x917474535431312074ba9186b795b495439581b2b982b182b93282615431816071603160216061507620b3204395b2658093907398639753925381b2635260527532b0515431b621b68021505320 box30502_12_gram61_run0_eq (box30502_12_gram61_run32_eq)

def box30502_12_gram61 : Tree 12 := .close 39 0x917474535431312074ba9186b795b495439581b2b982b182b93282615431816071603160216061507620b3204395b2658093907398639753925381b2635260527532b0515431b621b68021505320
private theorem box30502_12_gram61_checked : box30502_12_gram61.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram61_run (by decide +kernel)

private def box30502_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram60_right.bind (run row30502Orientation.signs 32 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b1828261b3515431b621b680856081607160216061507620312095864395b26585938093907398639753925381b2635260527532b0515431b621b680856021505320))).map Grid.toRows)
private def box30502_12_gram62_run0 : Option (Grid 12) := box30502_12_gram62_run0Rows.map Grid.ofRows
private theorem box30502_12_gram62_run0_eq : (box30502_12_gram60_right.bind (run row30502Orientation.signs 32 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b1828261b3515431b621b680856081607160216061507620312095864395b26585938093907398639753925381b2635260527532b0515431b621b680856021505320)) = box30502_12_gram62_run0 := by decide +kernel

private def box30502_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram62_run0.bind (run row30502Orientation.signs 15 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b182))).map Grid.toRows)
private def box30502_12_gram62_run32 : Option (Grid 12) := box30502_12_gram62_run32Rows.map Grid.ofRows
private theorem box30502_12_gram62_run32_eq : (box30502_12_gram62_run0.bind (run row30502Orientation.signs 15 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b182)) = box30502_12_gram62_run32 := by decide +kernel

private theorem box30502_12_gram62_run : box30502_12_gram60_right.bind (run row30502Orientation.signs 47 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b1828261b3515431b621b680856081607160216061507620312095864395b26585938093907398639753925381b2635260527532b0515431b621b680856021505320) = box30502_12_gram62_run32 :=
  run_from_eq row30502Orientation.signs 32 15 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b1828261b3515431b621b680856081607160216061507620312095864395b26585938093907398639753925381b2635260527532b0515431b621b680856021505320 box30502_12_gram62_run0_eq (box30502_12_gram62_run32_eq)

def box30502_12_gram62 : Tree 12 := .close 47 0x917497537453543174ba95869186b795b4954395b765b95381b2b982b1828261b3515431b621b680856081607160216061507620312095864395b26585938093907398639753925381b2635260527532b0515431b621b680856021505320
private theorem box30502_12_gram62_checked : box30502_12_gram62.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram62_run (by decide +kernel)

def box30502_12_gram60 : Tree 12 := .split 14 0xb1824395543181604310809390739753907298327532703253203120 0 5 (199006720202971) box30502_12_gram61 box30502_12_gram62
private theorem box30502_12_gram60_checked : box30502_12_gram60.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram56_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram60_run box30502_12_gram60_left_eq box30502_12_gram60_right_eq box30502_12_gram61_checked box30502_12_gram62_checked

def box30502_12_gram56 : Tree 12 := .split 10 0xb051b18281b2b182405181602160549760522150 2 3 (124610337458451) box30502_12_gram57 box30502_12_gram60
private theorem box30502_12_gram56_checked : box30502_12_gram56.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram56_run box30502_12_gram56_left_eq box30502_12_gram56_right_eq box30502_12_gram57_checked box30502_12_gram60_checked

def box30502_12_gram52 : Tree 12 := .split 0 0x0 0 5 (189422890477302) box30502_12_gram53 box30502_12_gram56
private theorem box30502_12_gram52_checked : box30502_12_gram52.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram52_run box30502_12_gram52_left_eq box30502_12_gram52_right_eq box30502_12_gram53_checked box30502_12_gram56_checked

private def box30502_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram51_right.bind (run row30502Orientation.signs 32 0xb082b051b680b160b2958093b982b082b932b051b680b3209086b2958093b982b182b082b051816090868093b18281609086809343109086809340515497908692839072983270323120))).map Grid.toRows)
private def box30502_12_gram63_run0 : Option (Grid 12) := box30502_12_gram63_run0Rows.map Grid.ofRows
private theorem box30502_12_gram63_run0_eq : (box30502_12_gram51_right.bind (run row30502Orientation.signs 32 0xb082b051b680b160b2958093b982b082b932b051b680b3209086b2958093b982b182b082b051816090868093b18281609086809343109086809340515497908692839072983270323120)) = box30502_12_gram63_run0 := by decide +kernel

private def box30502_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram63_run0.bind (run row30502Orientation.signs 5 0xb082b051b680b160b295))).map Grid.toRows)
private def box30502_12_gram63_run32 : Option (Grid 12) := box30502_12_gram63_run32Rows.map Grid.ofRows
private theorem box30502_12_gram63_run32_eq : (box30502_12_gram63_run0.bind (run row30502Orientation.signs 5 0xb082b051b680b160b295)) = box30502_12_gram63_run32 := by decide +kernel

private theorem box30502_12_gram63_run : box30502_12_gram51_right.bind (run row30502Orientation.signs 37 0xb082b051b680b160b2958093b982b082b932b051b680b3209086b2958093b982b182b082b051816090868093b18281609086809343109086809340515497908692839072983270323120) = box30502_12_gram63_run32 :=
  run_from_eq row30502Orientation.signs 32 5 0xb082b051b680b160b2958093b982b082b932b051b680b3209086b2958093b982b182b082b051816090868093b18281609086809343109086809340515497908692839072983270323120 box30502_12_gram63_run0_eq (box30502_12_gram63_run32_eq)

private def box30502_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram63_run32 0 0 0 5 (189422890477302) false).map Grid.toRows)
private def box30502_12_gram63_left : Option (Grid 12) := box30502_12_gram63_leftRows.map Grid.ofRows
private theorem box30502_12_gram63_left_eq : splitChild? row30502Orientation.signs box30502_12_gram63_run32 0 0 0 5 (189422890477302) false = box30502_12_gram63_left := by decide +kernel

private def box30502_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram63_run32 0 0 0 5 (189422890477302) true).map Grid.toRows)
private def box30502_12_gram63_right : Option (Grid 12) := box30502_12_gram63_rightRows.map Grid.ofRows
private theorem box30502_12_gram63_right_eq : splitChild? row30502Orientation.signs box30502_12_gram63_run32 0 0 0 5 (189422890477302) true = box30502_12_gram63_right := by decide +kernel

private def box30502_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram63_left.bind (run row30502Orientation.signs 18 0xb298b29592b3b98398b2b392b982b932b320b2959253b982b9329532b051b160b3205320))).map Grid.toRows)
private def box30502_12_gram64_run0 : Option (Grid 12) := box30502_12_gram64_run0Rows.map Grid.ofRows
private theorem box30502_12_gram64_run0_eq : (box30502_12_gram63_left.bind (run row30502Orientation.signs 18 0xb298b29592b3b98398b2b392b982b932b320b2959253b982b9329532b051b160b3205320)) = box30502_12_gram64_run0 := by decide +kernel

private theorem box30502_12_gram64_run : box30502_12_gram63_left.bind (run row30502Orientation.signs 18 0xb298b29592b3b98398b2b392b982b932b320b2959253b982b9329532b051b160b3205320) = box30502_12_gram64_run0 :=
  box30502_12_gram64_run0_eq

def box30502_12_gram64 : Tree 12 := .close 18 0xb298b29592b3b98398b2b392b982b932b320b2959253b982b9329532b051b160b3205320
private theorem box30502_12_gram64_checked : box30502_12_gram64.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box30502_12_gram64_run (by decide +kernel)

private def box30502_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram63_right.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b3203120639890864395b29580939863b982b182b0515431816021609230632031204310a5979086b2959753925381b2b982b1826052b93275324051543181602150b3205320))).map Grid.toRows)
private def box30502_12_gram65_run0 : Option (Grid 12) := box30502_12_gram65_run0Rows.map Grid.ofRows
private theorem box30502_12_gram65_run0_eq : (box30502_12_gram63_right.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b3203120639890864395b29580939863b982b182b0515431816021609230632031204310a5979086b2959753925381b2b982b1826052b93275324051543181602150b3205320)) = box30502_12_gram65_run0 := by decide +kernel

private def box30502_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram65_run0.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b32031206398))).map Grid.toRows)
private def box30502_12_gram65_run32 : Option (Grid 12) := box30502_12_gram65_run32Rows.map Grid.ofRows
private theorem box30502_12_gram65_run32_eq : (box30502_12_gram65_run0.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b32031206398)) = box30502_12_gram65_run32 := by decide +kernel

private def box30502_12_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram65_run32.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b3206398))).map Grid.toRows)
private def box30502_12_gram65_run64 : Option (Grid 12) := box30502_12_gram65_run64Rows.map Grid.ofRows
private theorem box30502_12_gram65_run64_eq : (box30502_12_gram65_run32.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b3206398)) = box30502_12_gram65_run64 := by decide +kernel

private def box30502_12_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram65_run64.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795))).map Grid.toRows)
private def box30502_12_gram65_run96 : Option (Grid 12) := box30502_12_gram65_run96Rows.map Grid.ofRows
private theorem box30502_12_gram65_run96_eq : (box30502_12_gram65_run64.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795)) = box30502_12_gram65_run96 := by decide +kernel

private def box30502_12_gram65_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram65_run96.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b051))).map Grid.toRows)
private def box30502_12_gram65_run128 : Option (Grid 12) := box30502_12_gram65_run128Rows.map Grid.ofRows
private theorem box30502_12_gram65_run128_eq : (box30502_12_gram65_run96.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b051)) = box30502_12_gram65_run128 := by decide +kernel

private def box30502_12_gram65_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram65_run128.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983))).map Grid.toRows)
private def box30502_12_gram65_run160 : Option (Grid 12) := box30502_12_gram65_run160Rows.map Grid.ofRows
private theorem box30502_12_gram65_run160_eq : (box30502_12_gram65_run128.bind (run row30502Orientation.signs 32 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983)) = box30502_12_gram65_run160 := by decide +kernel

private def box30502_12_gram65_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram65_run160.bind (run row30502Orientation.signs 1 0x31a7))).map Grid.toRows)
private def box30502_12_gram65_run192 : Option (Grid 12) := box30502_12_gram65_run192Rows.map Grid.ofRows
private theorem box30502_12_gram65_run192_eq : (box30502_12_gram65_run160.bind (run row30502Orientation.signs 1 0x31a7)) = box30502_12_gram65_run192 := by decide +kernel

private theorem box30502_12_gram65_run : box30502_12_gram63_right.bind (run row30502Orientation.signs 193 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b3203120639890864395b29580939863b982b182b0515431816021609230632031204310a5979086b2959753925381b2b982b1826052b93275324051543181602150b3205320) = box30502_12_gram65_run192 :=
  run_from_eq row30502Orientation.signs 32 161 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b3203120639890864395b29580939863b982b182b0515431816021609230632031204310a5979086b2959753925381b2b982b1826052b93275324051543181602150b3205320 box30502_12_gram65_run0_eq (run_from_eq row30502Orientation.signs 32 129 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b32031206398 box30502_12_gram65_run32_eq (run_from_eq row30502Orientation.signs 32 97 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b3206398 box30502_12_gram65_run64_eq (run_from_eq row30502Orientation.signs 32 65 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795 box30502_12_gram65_run96_eq (run_from_eq row30502Orientation.signs 32 33 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b051 box30502_12_gram65_run128_eq (run_from_eq row30502Orientation.signs 32 1 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983 box30502_12_gram65_run160_eq (box30502_12_gram65_run192_eq))))))

def box30502_12_gram65 : Tree 12 := .close 193 0x31a7317571a4a194a354a9837453a153a892a37275325431a8b0716053203120a5b9a2b971b970b9b7a932a791b561b574a543a54395b295a375a954a3548093a983a273a0737692b982b932b0515431b621a8b0b680b1609230b320a5b9a2b9a0b970b9b7a9b097a097908643a5b7954395b295a375a954a3548093b982b932b0515431b621b6809230b320a5b9b7a990864395b2954375a954a8b380939863b392b982b182a372a072b932b051543181609230b32074baa5b9a2b963989086b795b4954395b295a95480939863b982b182b932b051543181609230b320a5b9639890864395b295a9548093986381b2b982b182b932b051543181609230b320639890864395b295a094a9748093986381b2b982b182b932543181609230b3206398908661b54395b2958093986381b2b932b0515431b621b6809230b3203120639890864395b29580939863b982b182b0515431816021609230632031204310a5979086b2959753925381b2b982b1826052b93275324051543181602150b3205320
private theorem box30502_12_gram65_checked : box30502_12_gram65.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram65_run (by decide +kernel)

def box30502_12_gram63 : Tree 12 := .split 37 0xb082b051b680b160b2958093b982b082b932b051b680b3209086b2958093b982b182b082b051816090868093b18281609086809343109086809340515497908692839072983270323120 0 5 (189422890477302) box30502_12_gram64 box30502_12_gram65
private theorem box30502_12_gram63_checked : box30502_12_gram63.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram63_run box30502_12_gram63_left_eq box30502_12_gram63_right_eq box30502_12_gram64_checked box30502_12_gram65_checked

def box30502_12_gram51 : Tree 12 := .split 4 0x2160812060522150 2 3 (135501690344450) box30502_12_gram52 box30502_12_gram63
private theorem box30502_12_gram51_checked : box30502_12_gram51.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram51_run box30502_12_gram51_left_eq box30502_12_gram51_right_eq box30502_12_gram52_checked box30502_12_gram63_checked

def box30502_12_gram49 : Tree 12 := .split 3 0x928381303120 0 5 (170255231025964) box30502_12_gram50 box30502_12_gram51
private theorem box30502_12_gram49_checked : box30502_12_gram49.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box30502_12_gram49_run box30502_12_gram49_left_eq box30502_12_gram49_right_eq box30502_12_gram50_checked box30502_12_gram51_checked

private def box30502_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram48_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_12_gram66_run0 : Option (Grid 12) := box30502_12_gram66_run0Rows.map Grid.ofRows
private theorem box30502_12_gram66_run0_eq : (box30502_12_gram48_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_12_gram66_run0 := by decide +kernel

private theorem box30502_12_gram66_run : box30502_12_gram48_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_12_gram66_run0 :=
  box30502_12_gram66_run0_eq

def box30502_12_gram66 : Tree 12 := .close 1 0x9832
private theorem box30502_12_gram66_checked : box30502_12_gram66.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box30502_12_gram66_run (by decide +kernel)

def box30502_12_gram48 : Tree 12 := .split 1 0x2160 2 3 (157284396116449) box30502_12_gram49 box30502_12_gram66
theorem box30502_12_gram48_checked : box30502_12_gram48.checkToFrom row30502Orientation.signs (fun _ => false) box30502_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box30502_12_gram48_run box30502_12_gram48_left_eq box30502_12_gram48_right_eq box30502_12_gram49_checked box30502_12_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
