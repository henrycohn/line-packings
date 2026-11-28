module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30503_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30503Pattern row30503Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box30503_1_start : Option (Grid 12) := box30503_1_startRows.map Grid.ofRows
private theorem box30503_1_start_eq : (some (angleStart row30503Pattern row30503Cuts (205265626766245, 206743370393976))) = box30503_1_start := by decide +kernel

private def box30503_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_start.bind (run row30503Orientation.signs 16 0x5386852032985086859292808093816390634297539690868193916340313160))).map Grid.toRows)
private def box30503_1_gram0_run0 : Option (Grid 12) := box30503_1_gram0_run0Rows.map Grid.ofRows
private theorem box30503_1_gram0_run0_eq : (box30503_1_start.bind (run row30503Orientation.signs 16 0x5386852032985086859292808093816390634297539690868193916340313160)) = box30503_1_gram0_run0 := by decide +kernel

private theorem box30503_1_gram0_run : box30503_1_start.bind (run row30503Orientation.signs 16 0x5386852032985086859292808093816390634297539690868193916340313160) = box30503_1_gram0_run0 :=
  box30503_1_gram0_run0_eq

private def box30503_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_1_gram0_run0 0 0 2 3 (116257792554932) false).map Grid.toRows)
private def box30503_1_gram0_left : Option (Grid 12) := box30503_1_gram0_leftRows.map Grid.ofRows
private theorem box30503_1_gram0_left_eq : splitChild? row30503Orientation.signs box30503_1_gram0_run0 0 0 2 3 (116257792554932) false = box30503_1_gram0_left := by decide +kernel

private def box30503_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_1_gram0_run0 0 0 2 3 (116257792554932) true).map Grid.toRows)
private def box30503_1_gram0_right : Option (Grid 12) := box30503_1_gram0_rightRows.map Grid.ofRows
private theorem box30503_1_gram0_right_eq : splitChild? row30503Orientation.signs box30503_1_gram0_run0 0 0 2 3 (116257792554932) true = box30503_1_gram0_right := by decide +kernel

private theorem box30503_1_gram1_run : box30503_1_gram0_left.bind (run row30503Orientation.signs 0 0x0) = box30503_1_gram0_left :=
  run_from_zero row30503Orientation.signs 0 box30503_1_gram0_left

private def box30503_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_1_gram0_left 0 0 2 3 (85540471981595) false).map Grid.toRows)
private def box30503_1_gram1_left : Option (Grid 12) := box30503_1_gram1_leftRows.map Grid.ofRows
private theorem box30503_1_gram1_left_eq : splitChild? row30503Orientation.signs box30503_1_gram0_left 0 0 2 3 (85540471981595) false = box30503_1_gram1_left := by decide +kernel

private def box30503_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_1_gram0_left 0 0 2 3 (85540471981595) true).map Grid.toRows)
private def box30503_1_gram1_right : Option (Grid 12) := box30503_1_gram1_rightRows.map Grid.ofRows
private theorem box30503_1_gram1_right_eq : splitChild? row30503Orientation.signs box30503_1_gram0_left 0 0 2 3 (85540471981595) true = box30503_1_gram1_right := by decide +kernel

private def box30503_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_gram1_left.bind (run row30503Orientation.signs 2 0x65325320))).map Grid.toRows)
private def box30503_1_gram2_run0 : Option (Grid 12) := box30503_1_gram2_run0Rows.map Grid.ofRows
private theorem box30503_1_gram2_run0_eq : (box30503_1_gram1_left.bind (run row30503Orientation.signs 2 0x65325320)) = box30503_1_gram2_run0 := by decide +kernel

private theorem box30503_1_gram2_run : box30503_1_gram1_left.bind (run row30503Orientation.signs 2 0x65325320) = box30503_1_gram2_run0 :=
  box30503_1_gram2_run0_eq

def box30503_1_gram2 : Tree 12 := .close 2 0x65325320
private theorem box30503_1_gram2_checked : box30503_1_gram2.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box30503_1_gram2_run (by decide +kernel)

private def box30503_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_gram1_right.bind (run row30503Orientation.signs 2 0x53625320))).map Grid.toRows)
private def box30503_1_gram3_run0 : Option (Grid 12) := box30503_1_gram3_run0Rows.map Grid.ofRows
private theorem box30503_1_gram3_run0_eq : (box30503_1_gram1_right.bind (run row30503Orientation.signs 2 0x53625320)) = box30503_1_gram3_run0 := by decide +kernel

private theorem box30503_1_gram3_run : box30503_1_gram1_right.bind (run row30503Orientation.signs 2 0x53625320) = box30503_1_gram3_run0 :=
  box30503_1_gram3_run0_eq

def box30503_1_gram3 : Tree 12 := .close 2 0x53625320
private theorem box30503_1_gram3_checked : box30503_1_gram3.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box30503_1_gram3_run (by decide +kernel)

def box30503_1_gram1 : Tree 12 := .split 0 0x0 2 3 (85540471981595) box30503_1_gram2 box30503_1_gram3
private theorem box30503_1_gram1_checked : box30503_1_gram1.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30503_1_gram1_run box30503_1_gram1_left_eq box30503_1_gram1_right_eq box30503_1_gram2_checked box30503_1_gram3_checked

private def box30503_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_gram0_right.bind (run row30503Orientation.signs 14 0x85205086b082b698b098b295b982b295b9827130b295b98292302130))).map Grid.toRows)
private def box30503_1_gram4_run0 : Option (Grid 12) := box30503_1_gram4_run0Rows.map Grid.ofRows
private theorem box30503_1_gram4_run0_eq : (box30503_1_gram0_right.bind (run row30503Orientation.signs 14 0x85205086b082b698b098b295b982b295b9827130b295b98292302130)) = box30503_1_gram4_run0 := by decide +kernel

private theorem box30503_1_gram4_run : box30503_1_gram0_right.bind (run row30503Orientation.signs 14 0x85205086b082b698b098b295b982b295b9827130b295b98292302130) = box30503_1_gram4_run0 :=
  box30503_1_gram4_run0_eq

private def box30503_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_1_gram4_run0 0 0 2 3 (146975113128269) false).map Grid.toRows)
private def box30503_1_gram4_left : Option (Grid 12) := box30503_1_gram4_leftRows.map Grid.ofRows
private theorem box30503_1_gram4_left_eq : splitChild? row30503Orientation.signs box30503_1_gram4_run0 0 0 2 3 (146975113128269) false = box30503_1_gram4_left := by decide +kernel

private def box30503_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_1_gram4_run0 0 0 2 3 (146975113128269) true).map Grid.toRows)
private def box30503_1_gram4_right : Option (Grid 12) := box30503_1_gram4_rightRows.map Grid.ofRows
private theorem box30503_1_gram4_right_eq : splitChild? row30503Orientation.signs box30503_1_gram4_run0 0 0 2 3 (146975113128269) true = box30503_1_gram4_right := by decide +kernel

private def box30503_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_gram4_left.bind (run row30503Orientation.signs 32 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b290b2b7927192b982b482b182b082428140814231218074ba21b881b5b795b295b482b1824231428021b8958681b580938563b1639753765390b29230b3205320))).map Grid.toRows)
private def box30503_1_gram5_run0 : Option (Grid 12) := box30503_1_gram5_run0Rows.map Grid.ofRows
private theorem box30503_1_gram5_run0_eq : (box30503_1_gram4_left.bind (run row30503Orientation.signs 32 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b290b2b7927192b982b482b182b082428140814231218074ba21b881b5b795b295b482b1824231428021b8958681b580938563b1639753765390b29230b3205320)) = box30503_1_gram5_run0 := by decide +kernel

private def box30503_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_gram5_run0.bind (run row30503Orientation.signs 29 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b2))).map Grid.toRows)
private def box30503_1_gram5_run32 : Option (Grid 12) := box30503_1_gram5_run32Rows.map Grid.ofRows
private theorem box30503_1_gram5_run32_eq : (box30503_1_gram5_run0.bind (run row30503Orientation.signs 29 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b2)) = box30503_1_gram5_run32 := by decide +kernel

private theorem box30503_1_gram5_run : box30503_1_gram4_left.bind (run row30503Orientation.signs 61 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b290b2b7927192b982b482b182b082428140814231218074ba21b881b5b795b295b482b1824231428021b8958681b580938563b1639753765390b29230b3205320) = box30503_1_gram5_run32 :=
  run_from_eq row30503Orientation.signs 32 29 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b290b2b7927192b982b482b182b082428140814231218074ba21b881b5b795b295b482b1824231428021b8958681b580938563b1639753765390b29230b3205320 box30503_1_gram5_run0_eq (box30503_1_gram5_run32_eq)

def box30503_1_gram5 : Tree 12 := .close 61 0x9754975375625362763254715371327176317621218074ba31867194809381b290b2b482b18271324280218074ba429791b5b795b295809381b290b2b7927192b982b482b182b082428140814231218074ba21b881b5b795b295b482b1824231428021b8958681b580938563b1639753765390b29230b3205320
private theorem box30503_1_gram5_checked : box30503_1_gram5.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box30503_1_gram5_run (by decide +kernel)

private def box30503_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_1_gram4_right.bind (run row30503Orientation.signs 1 0x6032))).map Grid.toRows)
private def box30503_1_gram6_run0 : Option (Grid 12) := box30503_1_gram6_run0Rows.map Grid.ofRows
private theorem box30503_1_gram6_run0_eq : (box30503_1_gram4_right.bind (run row30503Orientation.signs 1 0x6032)) = box30503_1_gram6_run0 := by decide +kernel

private theorem box30503_1_gram6_run : box30503_1_gram4_right.bind (run row30503Orientation.signs 1 0x6032) = box30503_1_gram6_run0 :=
  box30503_1_gram6_run0_eq

def box30503_1_gram6 : Tree 12 := .close 1 0x6032
private theorem box30503_1_gram6_checked : box30503_1_gram6.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box30503_1_gram6_run (by decide +kernel)

def box30503_1_gram4 : Tree 12 := .split 14 0x85205086b082b698b098b295b982b295b9827130b295b98292302130 2 3 (146975113128269) box30503_1_gram5 box30503_1_gram6
private theorem box30503_1_gram4_checked : box30503_1_gram4.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30503_1_gram4_run box30503_1_gram4_left_eq box30503_1_gram4_right_eq box30503_1_gram5_checked box30503_1_gram6_checked

def box30503_1_gram0 : Tree 12 := .split 16 0x5386852032985086859292808093816390634297539690868193916340313160 2 3 (116257792554932) box30503_1_gram1 box30503_1_gram4
private theorem box30503_1_gram0_checked : box30503_1_gram0.checkToFrom row30503Orientation.signs (fun _ => false) box30503_1_start = true :=
  Tree.checkToFrom_split_eq box30503_1_gram0_run box30503_1_gram0_left_eq box30503_1_gram0_right_eq box30503_1_gram1_checked box30503_1_gram4_checked

def box30503_1 : CoherenceTree 12 := .box box30503_1_gram0

theorem box30503_1_checked : box30503_1.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30503Pattern) (s := row30503Orientation.signs) (cuts := row30503Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box30503_1_gram0)
    box30503_1_start_eq box30503_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
