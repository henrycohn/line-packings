module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box00.Bounds

/-! # Gram checks for row 30312 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30312_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram0_right.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a16571615265a1657121a6615265a1657121a66172615276a165a1))).map Grid.toRows)
private def box30312_0_gram30_run0 : Option (Grid 12) := box30312_0_gram30_run0Rows.map Grid.ofRows
private theorem box30312_0_gram30_run0_eq : (box30312_0_gram0_right.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a16571615265a1657121a6615265a1657121a66172615276a165a1)) = box30312_0_gram30_run0 := by decide +kernel

private def box30312_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram30_run0.bind (run row30312Orientation.signs 23 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5))).map Grid.toRows)
private def box30312_0_gram30_run32 : Option (Grid 12) := box30312_0_gram30_run32Rows.map Grid.ofRows
private theorem box30312_0_gram30_run32_eq : (box30312_0_gram30_run0.bind (run row30312Orientation.signs 23 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5)) = box30312_0_gram30_run32 := by decide +kernel

private theorem box30312_0_gram30_run : box30312_0_gram0_right.bind (run row30312Orientation.signs 55 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a16571615265a1657121a6615265a1657121a66172615276a165a1) = box30312_0_gram30_run32 :=
  run_from_eq row30312Orientation.signs 32 23 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a16571615265a1657121a6615265a1657121a66172615276a165a1 box30312_0_gram30_run0_eq (box30312_0_gram30_run32_eq)

private def box30312_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram30_run32 0 0 5 11 (-108883598559678) false).map Grid.toRows)
private def box30312_0_gram30_left : Option (Grid 12) := box30312_0_gram30_leftRows.map Grid.ofRows
private theorem box30312_0_gram30_left_eq : splitChild? row30312Orientation.signs box30312_0_gram30_run32 0 0 5 11 (-108883598559678) false = box30312_0_gram30_left := by decide +kernel

private def box30312_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram30_run32 0 0 5 11 (-108883598559678) true).map Grid.toRows)
private def box30312_0_gram30_right : Option (Grid 12) := box30312_0_gram30_rightRows.map Grid.ofRows
private theorem box30312_0_gram30_right_eq : splitChild? row30312Orientation.signs box30312_0_gram30_run32 0 0 5 11 (-108883598559678) true = box30312_0_gram30_right := by decide +kernel

private def box30312_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram30_left.bind (run row30312Orientation.signs 19 0x327172613120321021a6317663727162615276b165b132703120b1a9b1a5b195ba75a9757021))).map Grid.toRows)
private def box30312_0_gram31_run0 : Option (Grid 12) := box30312_0_gram31_run0Rows.map Grid.ofRows
private theorem box30312_0_gram31_run0_eq : (box30312_0_gram30_left.bind (run row30312Orientation.signs 19 0x327172613120321021a6317663727162615276b165b132703120b1a9b1a5b195ba75a9757021)) = box30312_0_gram31_run0 := by decide +kernel

private theorem box30312_0_gram31_run : box30312_0_gram30_left.bind (run row30312Orientation.signs 19 0x327172613120321021a6317663727162615276b165b132703120b1a9b1a5b195ba75a9757021) = box30312_0_gram31_run0 :=
  box30312_0_gram31_run0_eq

def box30312_0_gram31 : Tree 12 := .close 19 0x327172613120321021a6317663727162615276b165b132703120b1a9b1a5b195ba75a9757021
private theorem box30312_0_gram31_checked : box30312_0_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram31_run (by decide +kernel)

private def box30312_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram30_right.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6ba9672a5615265a16571a7617621))).map Grid.toRows)
private def box30312_0_gram32_run0 : Option (Grid 12) := box30312_0_gram32_run0Rows.map Grid.ofRows
private theorem box30312_0_gram32_run0_eq : (box30312_0_gram30_right.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6ba9672a5615265a16571a7617621)) = box30312_0_gram32_run0 := by decide +kernel

private def box30312_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram32_run0.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a1))).map Grid.toRows)
private def box30312_0_gram32_run32 : Option (Grid 12) := box30312_0_gram32_run32Rows.map Grid.ofRows
private theorem box30312_0_gram32_run32_eq : (box30312_0_gram32_run0.bind (run row30312Orientation.signs 32 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a1)) = box30312_0_gram32_run32 := by decide +kernel

private def box30312_0_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram32_run32.bind (run row30312Orientation.signs 21 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a7617621))).map Grid.toRows)
private def box30312_0_gram32_run64 : Option (Grid 12) := box30312_0_gram32_run64Rows.map Grid.ofRows
private theorem box30312_0_gram32_run64_eq : (box30312_0_gram32_run32.bind (run row30312Orientation.signs 21 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a7617621)) = box30312_0_gram32_run64 := by decide +kernel

private theorem box30312_0_gram32_run : box30312_0_gram30_right.bind (run row30312Orientation.signs 85 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6ba9672a5615265a16571a7617621) = box30312_0_gram32_run64 :=
  run_from_eq row30312Orientation.signs 32 53 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6ba9672a5615265a16571a7617621 box30312_0_gram32_run0_eq (run_from_eq row30312Orientation.signs 32 21 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a1 box30312_0_gram32_run32_eq (box30312_0_gram32_run64_eq))

private def box30312_0_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram32_run64 0 0 5 11 (-61246738316794) false).map Grid.toRows)
private def box30312_0_gram32_left : Option (Grid 12) := box30312_0_gram32_leftRows.map Grid.ofRows
private theorem box30312_0_gram32_left_eq : splitChild? row30312Orientation.signs box30312_0_gram32_run64 0 0 5 11 (-61246738316794) false = box30312_0_gram32_left := by decide +kernel

private def box30312_0_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_0_gram32_run64 0 0 5 11 (-61246738316794) true).map Grid.toRows)
private def box30312_0_gram32_right : Option (Grid 12) := box30312_0_gram32_rightRows.map Grid.ofRows
private theorem box30312_0_gram32_right_eq : splitChild? row30312Orientation.signs box30312_0_gram32_run64 0 0 5 11 (-61246738316794) true = box30312_0_gram32_right := by decide +kernel

private def box30312_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram32_left.bind (run row30312Orientation.signs 25 0x6152652121a6615265a16571762121a672a57162615276b165a16571a761762121a672a5b1a5b195615265a16571a7617621))).map Grid.toRows)
private def box30312_0_gram33_run0 : Option (Grid 12) := box30312_0_gram33_run0Rows.map Grid.ofRows
private theorem box30312_0_gram33_run0_eq : (box30312_0_gram32_left.bind (run row30312Orientation.signs 25 0x6152652121a6615265a16571762121a672a57162615276b165a16571a761762121a672a5b1a5b195615265a16571a7617621)) = box30312_0_gram33_run0 := by decide +kernel

private theorem box30312_0_gram33_run : box30312_0_gram32_left.bind (run row30312Orientation.signs 25 0x6152652121a6615265a16571762121a672a57162615276b165a16571a761762121a672a5b1a5b195615265a16571a7617621) = box30312_0_gram33_run0 :=
  box30312_0_gram33_run0_eq

def box30312_0_gram33 : Tree 12 := .close 25 0x6152652121a6615265a16571762121a672a57162615276b165a16571a761762121a672a5b1a5b195615265a16571a7617621
private theorem box30312_0_gram33_checked : box30312_0_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram32_left = true :=
  Tree.checkToFrom_close_eq box30312_0_gram33_run (by decide +kernel)

private def box30312_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_0_gram32_right.bind (run row30312Orientation.signs 22 0x652165b996b7b59721a697b5a2b59672ba61762176b9b1a996b7b597b297b27697b591a5a975b175967276a1))).map Grid.toRows)
private def box30312_0_gram34_run0 : Option (Grid 12) := box30312_0_gram34_run0Rows.map Grid.ofRows
private theorem box30312_0_gram34_run0_eq : (box30312_0_gram32_right.bind (run row30312Orientation.signs 22 0x652165b996b7b59721a697b5a2b59672ba61762176b9b1a996b7b597b297b27697b591a5a975b175967276a1)) = box30312_0_gram34_run0 := by decide +kernel

private theorem box30312_0_gram34_run : box30312_0_gram32_right.bind (run row30312Orientation.signs 22 0x652165b996b7b59721a697b5a2b59672ba61762176b9b1a996b7b597b297b27697b591a5a975b175967276a1) = box30312_0_gram34_run0 :=
  box30312_0_gram34_run0_eq

def box30312_0_gram34 : Tree 12 := .close 22 0x652165b996b7b59721a697b5a2b59672ba61762176b9b1a996b7b597b297b27697b591a5a975b175967276a1
private theorem box30312_0_gram34_checked : box30312_0_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram32_right = true :=
  Tree.checkToFrom_close_eq box30312_0_gram34_run (by decide +kernel)

def box30312_0_gram32 : Tree 12 := .split 85 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a6ba9672a5615265a16571a7617621 5 11 (-61246738316794) box30312_0_gram33 box30312_0_gram34
private theorem box30312_0_gram32_checked : box30312_0_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram32_run box30312_0_gram32_left_eq box30312_0_gram32_right_eq box30312_0_gram33_checked box30312_0_gram34_checked

def box30312_0_gram30 : Tree 12 := .split 55 0x21a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761762121a672a5615265a16571a761615265a16571615265a16571615265a1657121a6615265a16571615265a16571615265a1657121a6615265a1657121a66172615276a165a1 5 11 (-108883598559678) box30312_0_gram31 box30312_0_gram32
theorem box30312_0_gram30_checked : box30312_0_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30312_0_gram30_run box30312_0_gram30_left_eq box30312_0_gram30_right_eq box30312_0_gram31_checked box30312_0_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
