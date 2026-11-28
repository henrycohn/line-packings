module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11144Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11144 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11144_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11144Pattern row11144Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11144_15_start : Option (Grid 12) := box11144_15_startRows.map Grid.ofRows
private theorem box11144_15_start_eq : (some (angleStart row11144Pattern row11144Cuts (209329421742506, 209698857649439))) = box11144_15_start := by decide +kernel

private def box11144_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_start.bind (run row11144Orientation.signs 32 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b3984021214084b993b8b498b39884b985b7b486))).map Grid.toRows)
private def box11144_15_gram0_run0 : Option (Grid 12) := box11144_15_gram0_run0Rows.map Grid.ofRows
private theorem box11144_15_gram0_run0_eq : (box11144_15_start.bind (run row11144Orientation.signs 32 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b3984021214084b993b8b498b39884b985b7b486)) = box11144_15_gram0_run0 := by decide +kernel

private def box11144_15_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram0_run0.bind (run row11144Orientation.signs 32 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b9))).map Grid.toRows)
private def box11144_15_gram0_run32 : Option (Grid 12) := box11144_15_gram0_run32Rows.map Grid.ofRows
private theorem box11144_15_gram0_run32_eq : (box11144_15_gram0_run0.bind (run row11144Orientation.signs 32 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b9)) = box11144_15_gram0_run32 := by decide +kernel

private def box11144_15_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram0_run32.bind (run row11144Orientation.signs 2 0x84b993b8))).map Grid.toRows)
private def box11144_15_gram0_run64 : Option (Grid 12) := box11144_15_gram0_run64Rows.map Grid.ofRows
private theorem box11144_15_gram0_run64_eq : (box11144_15_gram0_run32.bind (run row11144Orientation.signs 2 0x84b993b8)) = box11144_15_gram0_run64 := by decide +kernel

private theorem box11144_15_gram0_run : box11144_15_start.bind (run row11144Orientation.signs 66 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b3984021214084b993b8b498b39884b985b7b486) = box11144_15_gram0_run64 :=
  run_from_eq row11144Orientation.signs 32 34 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b3984021214084b993b8b498b39884b985b7b486 box11144_15_gram0_run0_eq (run_from_eq row11144Orientation.signs 32 2 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b9 box11144_15_gram0_run32_eq (box11144_15_gram0_run64_eq))

private def box11144_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_15_gram0_run64 0 0 2 8 (-20128581811397) false).map Grid.toRows)
private def box11144_15_gram0_left : Option (Grid 12) := box11144_15_gram0_leftRows.map Grid.ofRows
private theorem box11144_15_gram0_left_eq : splitChild? row11144Orientation.signs box11144_15_gram0_run64 0 0 2 8 (-20128581811397) false = box11144_15_gram0_left := by decide +kernel

private def box11144_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_15_gram0_run64 0 0 2 8 (-20128581811397) true).map Grid.toRows)
private def box11144_15_gram0_right : Option (Grid 12) := box11144_15_gram0_rightRows.map Grid.ofRows
private theorem box11144_15_gram0_right_eq : splitChild? row11144Orientation.signs box11144_15_gram0_run64 0 0 2 8 (-20128581811397) true = box11144_15_gram0_right := by decide +kernel

private def box11144_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram0_left.bind (run row11144Orientation.signs 32 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b498b39843989384))).map Grid.toRows)
private def box11144_15_gram1_run0 : Option (Grid 12) := box11144_15_gram1_run0Rows.map Grid.ofRows
private theorem box11144_15_gram1_run0_eq : (box11144_15_gram0_left.bind (run row11144Orientation.signs 32 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b498b39843989384)) = box11144_15_gram1_run0 := by decide +kernel

private def box11144_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram1_run0.bind (run row11144Orientation.signs 32 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b3984398))).map Grid.toRows)
private def box11144_15_gram1_run32 : Option (Grid 12) := box11144_15_gram1_run32Rows.map Grid.ofRows
private theorem box11144_15_gram1_run32_eq : (box11144_15_gram1_run0.bind (run row11144Orientation.signs 32 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b3984398)) = box11144_15_gram1_run32 := by decide +kernel

private def box11144_15_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram1_run32.bind (run row11144Orientation.signs 7 0x84b9b39843989384b48384b993b8))).map Grid.toRows)
private def box11144_15_gram1_run64 : Option (Grid 12) := box11144_15_gram1_run64Rows.map Grid.ofRows
private theorem box11144_15_gram1_run64_eq : (box11144_15_gram1_run32.bind (run row11144Orientation.signs 7 0x84b9b39843989384b48384b993b8)) = box11144_15_gram1_run64 := by decide +kernel

private theorem box11144_15_gram1_run : box11144_15_gram0_left.bind (run row11144Orientation.signs 71 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b498b39843989384) = box11144_15_gram1_run64 :=
  run_from_eq row11144Orientation.signs 32 39 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b498b39843989384 box11144_15_gram1_run0_eq (run_from_eq row11144Orientation.signs 32 7 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b3984398 box11144_15_gram1_run32_eq (box11144_15_gram1_run64_eq))

private def box11144_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_15_gram1_run64 0 0 3 4 (70509611345015) false).map Grid.toRows)
private def box11144_15_gram1_left : Option (Grid 12) := box11144_15_gram1_leftRows.map Grid.ofRows
private theorem box11144_15_gram1_left_eq : splitChild? row11144Orientation.signs box11144_15_gram1_run64 0 0 3 4 (70509611345015) false = box11144_15_gram1_left := by decide +kernel

private def box11144_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11144Orientation.signs box11144_15_gram1_run64 0 0 3 4 (70509611345015) true).map Grid.toRows)
private def box11144_15_gram1_right : Option (Grid 12) := box11144_15_gram1_rightRows.map Grid.ofRows
private theorem box11144_15_gram1_right_eq : splitChild? row11144Orientation.signs box11144_15_gram1_run64 0 0 3 4 (70509611345015) true = box11144_15_gram1_right := by decide +kernel

private def box11144_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram1_left.bind (run row11144Orientation.signs 6 0x43b993b8b39893b4b394b483))).map Grid.toRows)
private def box11144_15_gram2_run0 : Option (Grid 12) := box11144_15_gram2_run0Rows.map Grid.ofRows
private theorem box11144_15_gram2_run0_eq : (box11144_15_gram1_left.bind (run row11144Orientation.signs 6 0x43b993b8b39893b4b394b483)) = box11144_15_gram2_run0 := by decide +kernel

private theorem box11144_15_gram2_run : box11144_15_gram1_left.bind (run row11144Orientation.signs 6 0x43b993b8b39893b4b394b483) = box11144_15_gram2_run0 :=
  box11144_15_gram2_run0_eq

def box11144_15_gram2 : Tree 12 := .close 6 0x43b993b8b39893b4b394b483
private theorem box11144_15_gram2_checked : box11144_15_gram2.checkToFrom row11144Orientation.signs (fun _ => false) box11144_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box11144_15_gram2_run (by decide +kernel)

private def box11144_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram1_right.bind (run row11144Orientation.signs 2 0xb483b463))).map Grid.toRows)
private def box11144_15_gram3_run0 : Option (Grid 12) := box11144_15_gram3_run0Rows.map Grid.ofRows
private theorem box11144_15_gram3_run0_eq : (box11144_15_gram1_right.bind (run row11144Orientation.signs 2 0xb483b463)) = box11144_15_gram3_run0 := by decide +kernel

private theorem box11144_15_gram3_run : box11144_15_gram1_right.bind (run row11144Orientation.signs 2 0xb483b463) = box11144_15_gram3_run0 :=
  box11144_15_gram3_run0_eq

def box11144_15_gram3 : Tree 12 := .close 2 0xb483b463
private theorem box11144_15_gram3_checked : box11144_15_gram3.checkToFrom row11144Orientation.signs (fun _ => false) box11144_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box11144_15_gram3_run (by decide +kernel)

def box11144_15_gram1 : Tree 12 := .split 71 0x84b9b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b39843989384b48384b993b8b498b39843989384 3 4 (70509611345015) box11144_15_gram2 box11144_15_gram3
private theorem box11144_15_gram1_checked : box11144_15_gram1.checkToFrom row11144Orientation.signs (fun _ => false) box11144_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11144_15_gram1_run box11144_15_gram1_left_eq box11144_15_gram1_right_eq box11144_15_gram2_checked box11144_15_gram3_checked

private def box11144_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11144_15_gram0_right.bind (run row11144Orientation.signs 22 0x2194918442832183924381434382814243212130321092b68295b27192412130b18696b4b194328491848173))).map Grid.toRows)
private def box11144_15_gram4_run0 : Option (Grid 12) := box11144_15_gram4_run0Rows.map Grid.ofRows
private theorem box11144_15_gram4_run0_eq : (box11144_15_gram0_right.bind (run row11144Orientation.signs 22 0x2194918442832183924381434382814243212130321092b68295b27192412130b18696b4b194328491848173)) = box11144_15_gram4_run0 := by decide +kernel

private theorem box11144_15_gram4_run : box11144_15_gram0_right.bind (run row11144Orientation.signs 22 0x2194918442832183924381434382814243212130321092b68295b27192412130b18696b4b194328491848173) = box11144_15_gram4_run0 :=
  box11144_15_gram4_run0_eq

def box11144_15_gram4 : Tree 12 := .close 22 0x2194918442832183924381434382814243212130321092b68295b27192412130b18696b4b194328491848173
private theorem box11144_15_gram4_checked : box11144_15_gram4.checkToFrom row11144Orientation.signs (fun _ => false) box11144_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box11144_15_gram4_run (by decide +kernel)

def box11144_15_gram0 : Tree 12 := .split 66 0x84b993b8b498b3984398938487b384b993b8b498b3984398938493b8b3984398938493b8b3984398938484b993b8b498b3984398938484b993b8b498b3984398938484b993b8b498b398439893848230321084b993b8b498b39843b69384214084b993b8b498b39843b684b993b8b498b3984021214084b993b8b498b39884b985b7b486 2 8 (-20128581811397) box11144_15_gram1 box11144_15_gram4
private theorem box11144_15_gram0_checked : box11144_15_gram0.checkToFrom row11144Orientation.signs (fun _ => false) box11144_15_start = true :=
  Tree.checkToFrom_split_eq box11144_15_gram0_run box11144_15_gram0_left_eq box11144_15_gram0_right_eq box11144_15_gram1_checked box11144_15_gram4_checked

def box11144_15 : CoherenceTree 12 := .box box11144_15_gram0

theorem box11144_15_checked : box11144_15.withAngles row11144Pattern row11144Orientation.signs row11144Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11144Pattern) (s := row11144Orientation.signs) (cuts := row11144Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11144_15_gram0)
    box11144_15_start_eq box11144_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
