module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11137Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11137 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11137_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11137Pattern row11137Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11137_0_start : Option (Grid 12) := box11137_0_startRows.map Grid.ofRows
private theorem box11137_0_start_eq : (some (angleStart row11137Pattern row11137Cuts (203787883138514, 204157319045446))) = box11137_0_start := by decide +kernel

private def box11137_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_0_start.bind (run row11137Orientation.signs 32 0xb496b694b496b694b496b694b671b49682a5b175b694b496a2b5b67175a9b295b1759175b194321095b75197917551a3214075a9b3a895b7b3a753a7ba97a1974021))).map Grid.toRows)
private def box11137_0_gram0_run0 : Option (Grid 12) := box11137_0_gram0_run0Rows.map Grid.ofRows
private theorem box11137_0_gram0_run0_eq : (box11137_0_start.bind (run row11137Orientation.signs 32 0xb496b694b496b694b496b694b671b49682a5b175b694b496a2b5b67175a9b295b1759175b194321095b75197917551a3214075a9b3a895b7b3a753a7ba97a1974021)) = box11137_0_gram0_run0 := by decide +kernel

private def box11137_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_0_gram0_run0.bind (run row11137Orientation.signs 1 0xb496))).map Grid.toRows)
private def box11137_0_gram0_run32 : Option (Grid 12) := box11137_0_gram0_run32Rows.map Grid.ofRows
private theorem box11137_0_gram0_run32_eq : (box11137_0_gram0_run0.bind (run row11137Orientation.signs 1 0xb496)) = box11137_0_gram0_run32 := by decide +kernel

private theorem box11137_0_gram0_run : box11137_0_start.bind (run row11137Orientation.signs 33 0xb496b694b496b694b496b694b671b49682a5b175b694b496a2b5b67175a9b295b1759175b194321095b75197917551a3214075a9b3a895b7b3a753a7ba97a1974021) = box11137_0_gram0_run32 :=
  run_from_eq row11137Orientation.signs 32 1 0xb496b694b496b694b496b694b671b49682a5b175b694b496a2b5b67175a9b295b1759175b194321095b75197917551a3214075a9b3a895b7b3a753a7ba97a1974021 box11137_0_gram0_run0_eq (box11137_0_gram0_run32_eq)

private def box11137_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_0_gram0_run32 0 0 1 10 (105084637282266) false).map Grid.toRows)
private def box11137_0_gram0_left : Option (Grid 12) := box11137_0_gram0_leftRows.map Grid.ofRows
private theorem box11137_0_gram0_left_eq : splitChild? row11137Orientation.signs box11137_0_gram0_run32 0 0 1 10 (105084637282266) false = box11137_0_gram0_left := by decide +kernel

private def box11137_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11137Orientation.signs box11137_0_gram0_run32 0 0 1 10 (105084637282266) true).map Grid.toRows)
private def box11137_0_gram0_right : Option (Grid 12) := box11137_0_gram0_rightRows.map Grid.ofRows
private theorem box11137_0_gram0_right_eq : splitChild? row11137Orientation.signs box11137_0_gram0_run32 0 0 1 10 (105084637282266) true = box11137_0_gram0_right := by decide +kernel

private def box11137_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_0_gram0_left.bind (run row11137Orientation.signs 22 0x31203276217672b571a3b24363a1a671a64175a9b3a8ba97b496438661a4b694a964a16471a363a1a671a641))).map Grid.toRows)
private def box11137_0_gram1_run0 : Option (Grid 12) := box11137_0_gram1_run0Rows.map Grid.ofRows
private theorem box11137_0_gram1_run0_eq : (box11137_0_gram0_left.bind (run row11137Orientation.signs 22 0x31203276217672b571a3b24363a1a671a64175a9b3a8ba97b496438661a4b694a964a16471a363a1a671a641)) = box11137_0_gram1_run0 := by decide +kernel

private theorem box11137_0_gram1_run : box11137_0_gram0_left.bind (run row11137Orientation.signs 22 0x31203276217672b571a3b24363a1a671a64175a9b3a8ba97b496438661a4b694a964a16471a363a1a671a641) = box11137_0_gram1_run0 :=
  box11137_0_gram1_run0_eq

def box11137_0_gram1 : Tree 12 := .close 22 0x31203276217672b571a3b24363a1a671a64175a9b3a8ba97b496438661a4b694a964a16471a363a1a671a641
private theorem box11137_0_gram1_checked : box11137_0_gram1.checkToFrom row11137Orientation.signs (fun _ => false) box11137_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box11137_0_gram1_run (by decide +kernel)

private def box11137_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_0_gram0_right.bind (run row11137Orientation.signs 32 0x321032a82176a2b572b582b4b27182717261824121303210b49632b4b69472a32130b49632b4b694b496b694b671b197b496b694b184b496b6944381b671b496b694b18481a3))).map Grid.toRows)
private def box11137_0_gram2_run0 : Option (Grid 12) := box11137_0_gram2_run0Rows.map Grid.ofRows
private theorem box11137_0_gram2_run0_eq : (box11137_0_gram0_right.bind (run row11137Orientation.signs 32 0x321032a82176a2b572b582b4b27182717261824121303210b49632b4b69472a32130b49632b4b694b496b694b671b197b496b694b184b496b6944381b671b496b694b18481a3)) = box11137_0_gram2_run0 := by decide +kernel

private def box11137_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11137_0_gram2_run0.bind (run row11137Orientation.signs 3 0x321032a82176))).map Grid.toRows)
private def box11137_0_gram2_run32 : Option (Grid 12) := box11137_0_gram2_run32Rows.map Grid.ofRows
private theorem box11137_0_gram2_run32_eq : (box11137_0_gram2_run0.bind (run row11137Orientation.signs 3 0x321032a82176)) = box11137_0_gram2_run32 := by decide +kernel

private theorem box11137_0_gram2_run : box11137_0_gram0_right.bind (run row11137Orientation.signs 35 0x321032a82176a2b572b582b4b27182717261824121303210b49632b4b69472a32130b49632b4b694b496b694b671b197b496b694b184b496b6944381b671b496b694b18481a3) = box11137_0_gram2_run32 :=
  run_from_eq row11137Orientation.signs 32 3 0x321032a82176a2b572b582b4b27182717261824121303210b49632b4b69472a32130b49632b4b694b496b694b671b197b496b694b184b496b6944381b671b496b694b18481a3 box11137_0_gram2_run0_eq (box11137_0_gram2_run32_eq)

def box11137_0_gram2 : Tree 12 := .close 35 0x321032a82176a2b572b582b4b27182717261824121303210b49632b4b69472a32130b49632b4b694b496b694b671b197b496b694b184b496b6944381b671b496b694b18481a3
private theorem box11137_0_gram2_checked : box11137_0_gram2.checkToFrom row11137Orientation.signs (fun _ => false) box11137_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11137_0_gram2_run (by decide +kernel)

def box11137_0_gram0 : Tree 12 := .split 33 0xb496b694b496b694b496b694b671b49682a5b175b694b496a2b5b67175a9b295b1759175b194321095b75197917551a3214075a9b3a895b7b3a753a7ba97a1974021 1 10 (105084637282266) box11137_0_gram1 box11137_0_gram2
private theorem box11137_0_gram0_checked : box11137_0_gram0.checkToFrom row11137Orientation.signs (fun _ => false) box11137_0_start = true :=
  Tree.checkToFrom_split_eq box11137_0_gram0_run box11137_0_gram0_left_eq box11137_0_gram0_right_eq box11137_0_gram1_checked box11137_0_gram2_checked

def box11137_0 : CoherenceTree 12 := .box box11137_0_gram0

theorem box11137_0_checked : box11137_0.withAngles row11137Pattern row11137Orientation.signs row11137Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11137Pattern) (s := row11137Orientation.signs) (cuts := row11137Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11137_0_gram0)
    box11137_0_start_eq box11137_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
