module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box21997_2_start : Option (Grid 12) := box21997_2_startRows.map Grid.ofRows
private theorem box21997_2_start_eq : (some (angleStart row21997Pattern row21997Cuts (206004498580110, 206373934487043))) = box21997_2_start := by decide +kernel

private def box21997_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_2_start.bind (run row21997Orientation.signs 28 0x215321303210b2532153213032102153213032107185b083215371528051502121303210b1987385918595b385b3b0939583215321303210))).map Grid.toRows)
private def box21997_2_gram0_run0 : Option (Grid 12) := box21997_2_gram0_run0Rows.map Grid.ofRows
private theorem box21997_2_gram0_run0_eq : (box21997_2_start.bind (run row21997Orientation.signs 28 0x215321303210b2532153213032102153213032107185b083215371528051502121303210b1987385918595b385b3b0939583215321303210)) = box21997_2_gram0_run0 := by decide +kernel

private theorem box21997_2_gram0_run : box21997_2_start.bind (run row21997Orientation.signs 28 0x215321303210b2532153213032102153213032107185b083215371528051502121303210b1987385918595b385b3b0939583215321303210) = box21997_2_gram0_run0 :=
  box21997_2_gram0_run0_eq

private def box21997_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_2_gram0_run0 0 0 1 11 (124650955419173) false).map Grid.toRows)
private def box21997_2_gram0_left : Option (Grid 12) := box21997_2_gram0_leftRows.map Grid.ofRows
private theorem box21997_2_gram0_left_eq : splitChild? row21997Orientation.signs box21997_2_gram0_run0 0 0 1 11 (124650955419173) false = box21997_2_gram0_left := by decide +kernel

private def box21997_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_2_gram0_run0 0 0 1 11 (124650955419173) true).map Grid.toRows)
private def box21997_2_gram0_right : Option (Grid 12) := box21997_2_gram0_rightRows.map Grid.ofRows
private theorem box21997_2_gram0_right_eq : splitChild? row21997Orientation.signs box21997_2_gram0_run0 0 0 1 11 (124650955419173) true = box21997_2_gram0_right := by decide +kernel

private def box21997_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_2_gram0_left.bind (run row21997Orientation.signs 17 0x10b3b083b152b051b231803150212130321021b581b380b3b253b132b05121303210))).map Grid.toRows)
private def box21997_2_gram1_run0 : Option (Grid 12) := box21997_2_gram1_run0Rows.map Grid.ofRows
private theorem box21997_2_gram1_run0_eq : (box21997_2_gram0_left.bind (run row21997Orientation.signs 17 0x10b3b083b152b051b231803150212130321021b581b380b3b253b132b05121303210)) = box21997_2_gram1_run0 := by decide +kernel

private theorem box21997_2_gram1_run : box21997_2_gram0_left.bind (run row21997Orientation.signs 17 0x10b3b083b152b051b231803150212130321021b581b380b3b253b132b05121303210) = box21997_2_gram1_run0 :=
  box21997_2_gram1_run0_eq

def box21997_2_gram1 : Tree 12 := .close 17 0x10b3b083b152b051b231803150212130321021b581b380b3b253b132b05121303210
private theorem box21997_2_gram1_checked : box21997_2_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_2_gram1_run (by decide +kernel)

private def box21997_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_2_gram0_right.bind (run row21997Orientation.signs 32 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b73294a0a690a6402130321073b8a097b2532153b732a091619094602130321073b8a197a09790832153b73270917190321091b580b3b2537091b051502121303210))).map Grid.toRows)
private def box21997_2_gram2_run0 : Option (Grid 12) := box21997_2_gram2_run0Rows.map Grid.ofRows
private theorem box21997_2_gram2_run0_eq : (box21997_2_gram0_right.bind (run row21997Orientation.signs 32 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b73294a0a690a6402130321073b8a097b2532153b732a091619094602130321073b8a197a09790832153b73270917190321091b580b3b2537091b051502121303210)) = box21997_2_gram2_run0 := by decide +kernel

private def box21997_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_2_gram2_run0.bind (run row21997Orientation.signs 32 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b732))).map Grid.toRows)
private def box21997_2_gram2_run32 : Option (Grid 12) := box21997_2_gram2_run32Rows.map Grid.ofRows
private theorem box21997_2_gram2_run32_eq : (box21997_2_gram2_run0.bind (run row21997Orientation.signs 32 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b732)) = box21997_2_gram2_run32 := by decide +kernel

private def box21997_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_2_gram2_run32.bind (run row21997Orientation.signs 32 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a9))).map Grid.toRows)
private def box21997_2_gram2_run64 : Option (Grid 12) := box21997_2_gram2_run64Rows.map Grid.ofRows
private theorem box21997_2_gram2_run64_eq : (box21997_2_gram2_run32.bind (run row21997Orientation.signs 32 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a9)) = box21997_2_gram2_run64 := by decide +kernel

private def box21997_2_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_2_gram2_run64.bind (run row21997Orientation.signs 8 0xa073a3b273927092a062973297819261))).map Grid.toRows)
private def box21997_2_gram2_run96 : Option (Grid 12) := box21997_2_gram2_run96Rows.map Grid.ofRows
private theorem box21997_2_gram2_run96_eq : (box21997_2_gram2_run64.bind (run row21997Orientation.signs 8 0xa073a3b273927092a062973297819261)) = box21997_2_gram2_run96 := by decide +kernel

private theorem box21997_2_gram2_run : box21997_2_gram0_right.bind (run row21997Orientation.signs 104 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b73294a0a690a6402130321073b8a097b2532153b732a091619094602130321073b8a197a09790832153b73270917190321091b580b3b2537091b051502121303210) = box21997_2_gram2_run96 :=
  run_from_eq row21997Orientation.signs 32 72 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b73294a0a690a6402130321073b8a097b2532153b732a091619094602130321073b8a197a09790832153b73270917190321091b580b3b2537091b051502121303210 box21997_2_gram2_run0_eq (run_from_eq row21997Orientation.signs 32 40 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b732 box21997_2_gram2_run32_eq (run_from_eq row21997Orientation.signs 32 8 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a9 box21997_2_gram2_run64_eq (box21997_2_gram2_run96_eq)))

def box21997_2_gram2 : Tree 12 := .close 104 0xa073a3b273927092a062973297819261a29071906190a6402130321073baa3b970a960a9a297a09792a690a6219661a4a694a964a264a164a064b73242b0b4a094a0a690a390a190a960a640732070a960a940a973b8a097a287a094b732a89194a0a690a190a940a64070a940a973b8a097a06492b382b3b73294a0a690a9402130321070a973b8a064b2532153b73294a0a690a6402130321073b8a097b2532153b732a091619094602130321073b8a197a09790832153b73270917190321091b580b3b2537091b051502121303210
private theorem box21997_2_gram2_checked : box21997_2_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box21997_2_gram2_run (by decide +kernel)

def box21997_2_gram0 : Tree 12 := .split 28 0x215321303210b2532153213032102153213032107185b083215371528051502121303210b1987385918595b385b3b0939583215321303210 1 11 (124650955419173) box21997_2_gram1 box21997_2_gram2
private theorem box21997_2_gram0_checked : box21997_2_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_2_start = true :=
  Tree.checkToFrom_split_eq box21997_2_gram0_run box21997_2_gram0_left_eq box21997_2_gram0_right_eq box21997_2_gram1_checked box21997_2_gram2_checked

def box21997_2 : CoherenceTree 12 := .box box21997_2_gram0

theorem box21997_2_checked : box21997_2.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box21997_2_gram0)
    box21997_2_start_eq box21997_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
