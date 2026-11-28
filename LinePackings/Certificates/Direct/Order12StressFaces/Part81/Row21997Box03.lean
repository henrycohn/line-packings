module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box21997_3_start : Option (Grid 12) := box21997_3_startRows.map Grid.ofRows
private theorem box21997_3_start_eq : (some (angleStart row21997Pattern row21997Cuts (206373934487043, 206743370393976))) = box21997_3_start := by decide +kernel

private def box21997_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_start.bind (run row21997Orientation.signs 26 0x2153b253b13221303210b083b25321538051502121303210213071203210b2957385718595b385b3b09395832153325121303210))).map Grid.toRows)
private def box21997_3_gram0_run0 : Option (Grid 12) := box21997_3_gram0_run0Rows.map Grid.ofRows
private theorem box21997_3_gram0_run0_eq : (box21997_3_start.bind (run row21997Orientation.signs 26 0x2153b253b13221303210b083b25321538051502121303210213071203210b2957385718595b385b3b09395832153325121303210)) = box21997_3_gram0_run0 := by decide +kernel

private theorem box21997_3_gram0_run : box21997_3_start.bind (run row21997Orientation.signs 26 0x2153b253b13221303210b083b25321538051502121303210213071203210b2957385718595b385b3b09395832153325121303210) = box21997_3_gram0_run0 :=
  box21997_3_gram0_run0_eq

private def box21997_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_3_gram0_run0 0 0 1 11 (122586791915131) false).map Grid.toRows)
private def box21997_3_gram0_left : Option (Grid 12) := box21997_3_gram0_leftRows.map Grid.ofRows
private theorem box21997_3_gram0_left_eq : splitChild? row21997Orientation.signs box21997_3_gram0_run0 0 0 1 11 (122586791915131) false = box21997_3_gram0_left := by decide +kernel

private def box21997_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_3_gram0_run0 0 0 1 11 (122586791915131) true).map Grid.toRows)
private def box21997_3_gram0_right : Option (Grid 12) := box21997_3_gram0_rightRows.map Grid.ofRows
private theorem box21997_3_gram0_right_eq : splitChild? row21997Orientation.signs box21997_3_gram0_run0 0 0 1 11 (122586791915131) true = box21997_3_gram0_right := by decide +kernel

private def box21997_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram0_left.bind (run row21997Orientation.signs 17 0x10b3b083b152b03232b1b23180312130321021b581b380b3b253b132b05121303210))).map Grid.toRows)
private def box21997_3_gram1_run0 : Option (Grid 12) := box21997_3_gram1_run0Rows.map Grid.ofRows
private theorem box21997_3_gram1_run0_eq : (box21997_3_gram0_left.bind (run row21997Orientation.signs 17 0x10b3b083b152b03232b1b23180312130321021b581b380b3b253b132b05121303210)) = box21997_3_gram1_run0 := by decide +kernel

private theorem box21997_3_gram1_run : box21997_3_gram0_left.bind (run row21997Orientation.signs 17 0x10b3b083b152b03232b1b23180312130321021b581b380b3b253b132b05121303210) = box21997_3_gram1_run0 :=
  box21997_3_gram1_run0_eq

def box21997_3_gram1 : Tree 12 := .close 17 0x10b3b083b152b03232b1b23180312130321021b581b380b3b253b132b05121303210
private theorem box21997_3_gram1_checked : box21997_3_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_3_gram1_run (by decide +kernel)

private def box21997_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram0_right.bind (run row21997Orientation.signs 5 0xa1977190709171a991b5))).map Grid.toRows)
private def box21997_3_gram2_run0 : Option (Grid 12) := box21997_3_gram2_run0Rows.map Grid.ofRows
private theorem box21997_3_gram2_run0_eq : (box21997_3_gram0_right.bind (run row21997Orientation.signs 5 0xa1977190709171a991b5)) = box21997_3_gram2_run0 := by decide +kernel

private theorem box21997_3_gram2_run : box21997_3_gram0_right.bind (run row21997Orientation.signs 5 0xa1977190709171a991b5) = box21997_3_gram2_run0 :=
  box21997_3_gram2_run0_eq

private def box21997_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_3_gram2_run0 0 0 1 11 (145782293289649) false).map Grid.toRows)
private def box21997_3_gram2_left : Option (Grid 12) := box21997_3_gram2_leftRows.map Grid.ofRows
private theorem box21997_3_gram2_left_eq : splitChild? row21997Orientation.signs box21997_3_gram2_run0 0 0 1 11 (145782293289649) false = box21997_3_gram2_left := by decide +kernel

private def box21997_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_3_gram2_run0 0 0 1 11 (145782293289649) true).map Grid.toRows)
private def box21997_3_gram2_right : Option (Grid 12) := box21997_3_gram2_rightRows.map Grid.ofRows
private theorem box21997_3_gram2_right_eq : splitChild? row21997Orientation.signs box21997_3_gram2_run0 0 0 1 11 (145782293289649) true = box21997_3_gram2_right := by decide +kernel

private def box21997_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram2_left.bind (run row21997Orientation.signs 32 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b490946070a973b8a06460b2b73294a0b690a690a64073b860b2b732b690a69073b8a097b25360b2b732a091709132b073b8a0979083b253b73232b0b69091b580b3b051))).map Grid.toRows)
private def box21997_3_gram3_run0 : Option (Grid 12) := box21997_3_gram3_run0Rows.map Grid.ofRows
private theorem box21997_3_gram3_run0_eq : (box21997_3_gram2_left.bind (run row21997Orientation.signs 32 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b490946070a973b8a06460b2b73294a0b690a690a64073b860b2b732b690a69073b8a097b25360b2b732a091709132b073b8a0979083b253b73232b0b69091b580b3b051)) = box21997_3_gram3_run0 := by decide +kernel

private def box21997_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram3_run0.bind (run row21997Orientation.signs 32 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b4909460))).map Grid.toRows)
private def box21997_3_gram3_run32 : Option (Grid 12) := box21997_3_gram3_run32Rows.map Grid.ofRows
private theorem box21997_3_gram3_run32_eq : (box21997_3_gram3_run0.bind (run row21997Orientation.signs 32 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b4909460)) = box21997_3_gram3_run32 := by decide +kernel

private def box21997_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram3_run32.bind (run row21997Orientation.signs 32 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094))).map Grid.toRows)
private def box21997_3_gram3_run64 : Option (Grid 12) := box21997_3_gram3_run64Rows.map Grid.ofRows
private theorem box21997_3_gram3_run64_eq : (box21997_3_gram3_run32.bind (run row21997Orientation.signs 32 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094)) = box21997_3_gram3_run64 := by decide +kernel

private def box21997_3_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram3_run64.bind (run row21997Orientation.signs 15 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690))).map Grid.toRows)
private def box21997_3_gram3_run96 : Option (Grid 12) := box21997_3_gram3_run96Rows.map Grid.ofRows
private theorem box21997_3_gram3_run96_eq : (box21997_3_gram3_run64.bind (run row21997Orientation.signs 15 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690)) = box21997_3_gram3_run96 := by decide +kernel

private theorem box21997_3_gram3_run : box21997_3_gram2_left.bind (run row21997Orientation.signs 111 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b490946070a973b8a06460b2b73294a0b690a690a64073b860b2b732b690a69073b8a097b25360b2b732a091709132b073b8a0979083b253b73232b0b69091b580b3b051) = box21997_3_gram3_run96 :=
  run_from_eq row21997Orientation.signs 32 79 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b490946070a973b8a06460b2b73294a0b690a690a64073b860b2b732b690a69073b8a097b25360b2b732a091709132b073b8a0979083b253b73232b0b69091b580b3b051 box21997_3_gram3_run0_eq (run_from_eq row21997Orientation.signs 32 47 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b4909460 box21997_3_gram3_run32_eq (run_from_eq row21997Orientation.signs 32 15 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094 box21997_3_gram3_run64_eq (box21997_3_gram3_run96_eq)))

def box21997_3_gram3 : Tree 12 := .close 111 0xa286a875a5b3a2b382b3b2a38693b293a27363b2a39275329261b6a0b690a64021309210321073baa3b963b973b8a097a287219661a4a864a164a064b73286918491b6a0a690a390a1906190a960a64070a960a973b8a097847561a4a094a06460b2b732753254b1849194a0b690a690b4907490a1909460a940a640213074ba70a973b8a097a06492b382b3b25360b2b73232b0b4a0b690a690b490946070a973b8a06460b2b73294a0b690a690a64073b860b2b732b690a69073b8a097b25360b2b732a091709132b073b8a0979083b253b73232b0b69091b580b3b051
private theorem box21997_3_gram3_checked : box21997_3_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21997_3_gram3_run (by decide +kernel)

private def box21997_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_3_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_3_gram4_run0 : Option (Grid 12) := box21997_3_gram4_run0Rows.map Grid.ofRows
private theorem box21997_3_gram4_run0_eq : (box21997_3_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_3_gram4_run0 := by decide +kernel

private theorem box21997_3_gram4_run : box21997_3_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_3_gram4_run0 :=
  box21997_3_gram4_run0_eq

def box21997_3_gram4 : Tree 12 := .close 1 0xb031
private theorem box21997_3_gram4_checked : box21997_3_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_3_gram4_run (by decide +kernel)

def box21997_3_gram2 : Tree 12 := .split 5 0xa1977190709171a991b5 1 11 (145782293289649) box21997_3_gram3 box21997_3_gram4
private theorem box21997_3_gram2_checked : box21997_3_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_3_gram2_run box21997_3_gram2_left_eq box21997_3_gram2_right_eq box21997_3_gram3_checked box21997_3_gram4_checked

def box21997_3_gram0 : Tree 12 := .split 26 0x2153b253b13221303210b083b25321538051502121303210213071203210b2957385718595b385b3b09395832153325121303210 1 11 (122586791915131) box21997_3_gram1 box21997_3_gram2
private theorem box21997_3_gram0_checked : box21997_3_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_3_start = true :=
  Tree.checkToFrom_split_eq box21997_3_gram0_run box21997_3_gram0_left_eq box21997_3_gram0_right_eq box21997_3_gram1_checked box21997_3_gram2_checked

def box21997_3 : CoherenceTree 12 := .box box21997_3_gram0

theorem box21997_3_checked : box21997_3.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box21997_3_gram0)
    box21997_3_start_eq box21997_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
