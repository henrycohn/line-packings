module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box05.Bounds

/-! # Gram checks for row 27758 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram20_left.bind (run row27758Orientation.signs 4 0x9540905395405091))).map Grid.toRows)
private def box27758_5_gram21_run0 : Option (Grid 12) := box27758_5_gram21_run0Rows.map Grid.ofRows
private theorem box27758_5_gram21_run0_eq : (box27758_5_gram20_left.bind (run row27758Orientation.signs 4 0x9540905395405091)) = box27758_5_gram21_run0 := by decide +kernel

private theorem box27758_5_gram21_run : box27758_5_gram20_left.bind (run row27758Orientation.signs 4 0x9540905395405091) = box27758_5_gram21_run0 :=
  box27758_5_gram21_run0_eq

private def box27758_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram21_run0 0 0 4 6 (-69132184190017) false).map Grid.toRows)
private def box27758_5_gram21_left : Option (Grid 12) := box27758_5_gram21_leftRows.map Grid.ofRows
private theorem box27758_5_gram21_left_eq : splitChild? row27758Orientation.signs box27758_5_gram21_run0 0 0 4 6 (-69132184190017) false = box27758_5_gram21_left := by decide +kernel

private def box27758_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram21_run0 0 0 4 6 (-69132184190017) true).map Grid.toRows)
private def box27758_5_gram21_right : Option (Grid 12) := box27758_5_gram21_rightRows.map Grid.ofRows
private theorem box27758_5_gram21_right_eq : splitChild? row27758Orientation.signs box27758_5_gram21_run0 0 0 4 6 (-69132184190017) true = box27758_5_gram21_right := by decide +kernel

private theorem box27758_5_gram22_run : box27758_5_gram21_left.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram21_left :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram21_left

private def box27758_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram21_left 0 0 1 9 (88187092656645) false).map Grid.toRows)
private def box27758_5_gram22_left : Option (Grid 12) := box27758_5_gram22_leftRows.map Grid.ofRows
private theorem box27758_5_gram22_left_eq : splitChild? row27758Orientation.signs box27758_5_gram21_left 0 0 1 9 (88187092656645) false = box27758_5_gram22_left := by decide +kernel

private def box27758_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram21_left 0 0 1 9 (88187092656645) true).map Grid.toRows)
private def box27758_5_gram22_right : Option (Grid 12) := box27758_5_gram22_rightRows.map Grid.ofRows
private theorem box27758_5_gram22_right_eq : splitChild? row27758Orientation.signs box27758_5_gram21_left 0 0 1 9 (88187092656645) true = box27758_5_gram22_right := by decide +kernel

private def box27758_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram22_left.bind (run row27758Orientation.signs 15 0x705470627591978140317694609481939153905353914391509140919741))).map Grid.toRows)
private def box27758_5_gram23_run0 : Option (Grid 12) := box27758_5_gram23_run0Rows.map Grid.ofRows
private theorem box27758_5_gram23_run0_eq : (box27758_5_gram22_left.bind (run row27758Orientation.signs 15 0x705470627591978140317694609481939153905353914391509140919741)) = box27758_5_gram23_run0 := by decide +kernel

private theorem box27758_5_gram23_run : box27758_5_gram22_left.bind (run row27758Orientation.signs 15 0x705470627591978140317694609481939153905353914391509140919741) = box27758_5_gram23_run0 :=
  box27758_5_gram23_run0_eq

def box27758_5_gram23 : Tree 12 := .close 15 0x705470627591978140317694609481939153905353914391509140919741
private theorem box27758_5_gram23_checked : box27758_5_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram23_run (by decide +kernel)

private def box27758_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram22_right.bind (run row27758Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27758_5_gram24_run0 : Option (Grid 12) := box27758_5_gram24_run0Rows.map Grid.ofRows
private theorem box27758_5_gram24_run0_eq : (box27758_5_gram22_right.bind (run row27758Orientation.signs 1 0x8193)) = box27758_5_gram24_run0 := by decide +kernel

private theorem box27758_5_gram24_run : box27758_5_gram22_right.bind (run row27758Orientation.signs 1 0x8193) = box27758_5_gram24_run0 :=
  box27758_5_gram24_run0_eq

private def box27758_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram24_run0 0 0 4 6 (-91944236588366) false).map Grid.toRows)
private def box27758_5_gram24_left : Option (Grid 12) := box27758_5_gram24_leftRows.map Grid.ofRows
private theorem box27758_5_gram24_left_eq : splitChild? row27758Orientation.signs box27758_5_gram24_run0 0 0 4 6 (-91944236588366) false = box27758_5_gram24_left := by decide +kernel

private def box27758_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram24_run0 0 0 4 6 (-91944236588366) true).map Grid.toRows)
private def box27758_5_gram24_right : Option (Grid 12) := box27758_5_gram24_rightRows.map Grid.ofRows
private theorem box27758_5_gram24_right_eq : splitChild? row27758Orientation.signs box27758_5_gram24_run0 0 0 4 6 (-91944236588366) true = box27758_5_gram24_right := by decide +kernel

private def box27758_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram24_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_5_gram25_run0 : Option (Grid 12) := box27758_5_gram25_run0Rows.map Grid.ofRows
private theorem box27758_5_gram25_run0_eq : (box27758_5_gram24_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_5_gram25_run0 := by decide +kernel

private theorem box27758_5_gram25_run : box27758_5_gram24_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_5_gram25_run0 :=
  box27758_5_gram25_run0_eq

private def box27758_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram25_run0 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27758_5_gram25_left : Option (Grid 12) := box27758_5_gram25_leftRows.map Grid.ofRows
private theorem box27758_5_gram25_left_eq : splitChild? row27758Orientation.signs box27758_5_gram25_run0 0 0 1 9 (107823326977222) false = box27758_5_gram25_left := by decide +kernel

private def box27758_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram25_run0 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27758_5_gram25_right : Option (Grid 12) := box27758_5_gram25_rightRows.map Grid.ofRows
private theorem box27758_5_gram25_right_eq : splitChild? row27758Orientation.signs box27758_5_gram25_run0 0 0 1 9 (107823326977222) true = box27758_5_gram25_right := by decide +kernel

private def box27758_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram25_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591509197419541))).map Grid.toRows)
private def box27758_5_gram26_run0 : Option (Grid 12) := box27758_5_gram26_run0Rows.map Grid.ofRows
private theorem box27758_5_gram26_run0_eq : (box27758_5_gram25_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591509197419541)) = box27758_5_gram26_run0 := by decide +kernel

private theorem box27758_5_gram26_run : box27758_5_gram25_left.bind (run row27758Orientation.signs 9 0x706276946094705490537591509197419541) = box27758_5_gram26_run0 :=
  box27758_5_gram26_run0_eq

def box27758_5_gram26 : Tree 12 := .close 9 0x706276946094705490537591509197419541
private theorem box27758_5_gram26_checked : box27758_5_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram26_run (by decide +kernel)

private def box27758_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram25_right.bind (run row27758Orientation.signs 32 0x97107062769460729741769471949764974176207194976470547062759176206094976470549053706253414031762060947054759143915091409195419031))).map Grid.toRows)
private def box27758_5_gram27_run0 : Option (Grid 12) := box27758_5_gram27_run0Rows.map Grid.ofRows
private theorem box27758_5_gram27_run0_eq : (box27758_5_gram25_right.bind (run row27758Orientation.signs 32 0x97107062769460729741769471949764974176207194976470547062759176206094976470549053706253414031762060947054759143915091409195419031)) = box27758_5_gram27_run0 := by decide +kernel

private theorem box27758_5_gram27_run : box27758_5_gram25_right.bind (run row27758Orientation.signs 32 0x97107062769460729741769471949764974176207194976470547062759176206094976470549053706253414031762060947054759143915091409195419031) = box27758_5_gram27_run0 :=
  box27758_5_gram27_run0_eq

def box27758_5_gram27 : Tree 12 := .close 32 0x97107062769460729741769471949764974176207194976470547062759176206094976470549053706253414031762060947054759143915091409195419031
private theorem box27758_5_gram27_checked : box27758_5_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram27_run (by decide +kernel)

def box27758_5_gram25 : Tree 12 := .split 1 0x9764 1 9 (107823326977222) box27758_5_gram26 box27758_5_gram27
private theorem box27758_5_gram25_checked : box27758_5_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram25_run box27758_5_gram25_left_eq box27758_5_gram25_right_eq box27758_5_gram26_checked box27758_5_gram27_checked

private theorem box27758_5_gram28_run : box27758_5_gram24_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram24_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram24_right

private def box27758_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram24_right 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27758_5_gram28_left : Option (Grid 12) := box27758_5_gram28_leftRows.map Grid.ofRows
private theorem box27758_5_gram28_left_eq : splitChild? row27758Orientation.signs box27758_5_gram24_right 0 0 1 9 (107823326977222) false = box27758_5_gram28_left := by decide +kernel

private def box27758_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram24_right 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27758_5_gram28_right : Option (Grid 12) := box27758_5_gram28_rightRows.map Grid.ofRows
private theorem box27758_5_gram28_right_eq : splitChild? row27758Orientation.signs box27758_5_gram24_right 0 0 1 9 (107823326977222) true = box27758_5_gram28_right := by decide +kernel

private def box27758_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram28_left.bind (run row27758Orientation.signs 32 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a671947094609465749764736470549053759195407620709460949764705490537591978153414031762052106094705481939053759143915091978197419541))).map Grid.toRows)
private def box27758_5_gram29_run0 : Option (Grid 12) := box27758_5_gram29_run0Rows.map Grid.ofRows
private theorem box27758_5_gram29_run0_eq : (box27758_5_gram28_left.bind (run row27758Orientation.signs 32 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a671947094609465749764736470549053759195407620709460949764705490537591978153414031762052106094705481939053759143915091978197419541)) = box27758_5_gram29_run0 := by decide +kernel

private def box27758_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram29_run0.bind (run row27758Orientation.signs 26 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a6))).map Grid.toRows)
private def box27758_5_gram29_run32 : Option (Grid 12) := box27758_5_gram29_run32Rows.map Grid.ofRows
private theorem box27758_5_gram29_run32_eq : (box27758_5_gram29_run0.bind (run row27758Orientation.signs 26 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a6)) = box27758_5_gram29_run32 := by decide +kernel

private theorem box27758_5_gram29_run : box27758_5_gram28_left.bind (run row27758Orientation.signs 58 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a671947094609465749764736470549053759195407620709460949764705490537591978153414031762052106094705481939053759143915091978197419541) = box27758_5_gram29_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a671947094609465749764736470549053759195407620709460949764705490537591978153414031762052106094705481939053759143915091978197419541 box27758_5_gram29_run0_eq (box27758_5_gram29_run32_eq)

def box27758_5_gram29 : Tree 12 := .close 58 0x971070959764706297417590649076207694719497646072706276327391974132507694719497645273974175413250762052a671947094609465749764736470549053759195407620709460949764705490537591978153414031762052106094705481939053759143915091978197419541
private theorem box27758_5_gram29_checked : box27758_5_gram29.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram29_run (by decide +kernel)

private def box27758_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram28_right.bind (run row27758Orientation.signs 24 0x705475919764762070546094b58475848593905380918541534150414031823070948493819343918091509195419031))).map Grid.toRows)
private def box27758_5_gram30_run0 : Option (Grid 12) := box27758_5_gram30_run0Rows.map Grid.ofRows
private theorem box27758_5_gram30_run0_eq : (box27758_5_gram28_right.bind (run row27758Orientation.signs 24 0x705475919764762070546094b58475848593905380918541534150414031823070948493819343918091509195419031)) = box27758_5_gram30_run0 := by decide +kernel

private theorem box27758_5_gram30_run : box27758_5_gram28_right.bind (run row27758Orientation.signs 24 0x705475919764762070546094b58475848593905380918541534150414031823070948493819343918091509195419031) = box27758_5_gram30_run0 :=
  box27758_5_gram30_run0_eq

private def box27758_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram30_run0 0 0 4 6 (-80538210389192) false).map Grid.toRows)
private def box27758_5_gram30_left : Option (Grid 12) := box27758_5_gram30_leftRows.map Grid.ofRows
private theorem box27758_5_gram30_left_eq : splitChild? row27758Orientation.signs box27758_5_gram30_run0 0 0 4 6 (-80538210389192) false = box27758_5_gram30_left := by decide +kernel

private def box27758_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram30_run0 0 0 4 6 (-80538210389192) true).map Grid.toRows)
private def box27758_5_gram30_right : Option (Grid 12) := box27758_5_gram30_rightRows.map Grid.ofRows
private theorem box27758_5_gram30_right_eq : splitChild? row27758Orientation.signs box27758_5_gram30_run0 0 0 4 6 (-80538210389192) true = box27758_5_gram30_right := by decide +kernel

private def box27758_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram30_left.bind (run row27758Orientation.signs 32 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273a841a45032505273a461a0613250a1656574736452737541325076207194527497647364a164a062706242818261526142602160762086946194709460946574))).map Grid.toRows)
private def box27758_5_gram31_run0 : Option (Grid 12) := box27758_5_gram31_run0Rows.map Grid.ofRows
private theorem box27758_5_gram31_run0_eq : (box27758_5_gram30_left.bind (run row27758Orientation.signs 32 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273a841a45032505273a461a0613250a1656574736452737541325076207194527497647364a164a062706242818261526142602160762086946194709460946574)) = box27758_5_gram31_run0 := by decide +kernel

private def box27758_5_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram31_run0.bind (run row27758Orientation.signs 32 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273))).map Grid.toRows)
private def box27758_5_gram31_run32 : Option (Grid 12) := box27758_5_gram31_run32Rows.map Grid.ofRows
private theorem box27758_5_gram31_run32_eq : (box27758_5_gram31_run0.bind (run row27758Orientation.signs 32 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273)) = box27758_5_gram31_run32 := by decide +kernel

private def box27758_5_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram31_run32.bind (run row27758Orientation.signs 4 0xa86486a1a481a851))).map Grid.toRows)
private def box27758_5_gram31_run64 : Option (Grid 12) := box27758_5_gram31_run64Rows.map Grid.ofRows
private theorem box27758_5_gram31_run64_eq : (box27758_5_gram31_run32.bind (run row27758Orientation.signs 4 0xa86486a1a481a851)) = box27758_5_gram31_run64 := by decide +kernel

private theorem box27758_5_gram31_run : box27758_5_gram30_left.bind (run row27758Orientation.signs 68 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273a841a45032505273a461a0613250a1656574736452737541325076207194527497647364a164a062706242818261526142602160762086946194709460946574) = box27758_5_gram31_run64 :=
  run_from_eq row27758Orientation.signs 32 36 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273a841a45032505273a461a0613250a1656574736452737541325076207194527497647364a164a062706242818261526142602160762086946194709460946574 box27758_5_gram31_run0_eq (run_from_eq row27758Orientation.signs 32 4 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273 box27758_5_gram31_run32_eq (box27758_5_gram31_run64_eq))

def box27758_5_gram31 : Tree 12 := .close 68 0xa86486a1a481a851a451845185ba86a5a165b584a184657465a376328451a841a3413250a15085baa3988695a085a1656574736452737632a841a950a450325085baa085a0845273a841a45032505273a461a0613250a1656574736452737541325076207194527497647364a164a062706242818261526142602160762086946194709460946574
private theorem box27758_5_gram31_checked : box27758_5_gram31.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram31_run (by decide +kernel)

private def box27758_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram30_right.bind (run row27758Orientation.signs 6 0x52a665747364762070626094))).map Grid.toRows)
private def box27758_5_gram32_run0 : Option (Grid 12) := box27758_5_gram32_run0Rows.map Grid.ofRows
private theorem box27758_5_gram32_run0_eq : (box27758_5_gram30_right.bind (run row27758Orientation.signs 6 0x52a665747364762070626094)) = box27758_5_gram32_run0 := by decide +kernel

private theorem box27758_5_gram32_run : box27758_5_gram30_right.bind (run row27758Orientation.signs 6 0x52a665747364762070626094) = box27758_5_gram32_run0 :=
  box27758_5_gram32_run0_eq

private def box27758_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram32_run0 0 0 1 9 (117641444137511) false).map Grid.toRows)
private def box27758_5_gram32_left : Option (Grid 12) := box27758_5_gram32_leftRows.map Grid.ofRows
private theorem box27758_5_gram32_left_eq : splitChild? row27758Orientation.signs box27758_5_gram32_run0 0 0 1 9 (117641444137511) false = box27758_5_gram32_left := by decide +kernel

private def box27758_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram32_run0 0 0 1 9 (117641444137511) true).map Grid.toRows)
private def box27758_5_gram32_right : Option (Grid 12) := box27758_5_gram32_rightRows.map Grid.ofRows
private theorem box27758_5_gram32_right_eq : splitChild? row27758Orientation.signs box27758_5_gram32_run0 0 0 1 9 (117641444137511) true = box27758_5_gram32_right := by decide +kernel

private def box27758_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram32_left.bind (run row27758Orientation.signs 32 0xa085a065a08465747632759180915091a061a450325095406540a1656094657497647364859352739053a062a0515341403132507620a495a16565946194609473647054819352734391509195419031))).map Grid.toRows)
private def box27758_5_gram33_run0 : Option (Grid 12) := box27758_5_gram33_run0Rows.map Grid.ofRows
private theorem box27758_5_gram33_run0_eq : (box27758_5_gram32_left.bind (run row27758Orientation.signs 32 0xa085a065a08465747632759180915091a061a450325095406540a1656094657497647364859352739053a062a0515341403132507620a495a16565946194609473647054819352734391509195419031)) = box27758_5_gram33_run0 := by decide +kernel

private def box27758_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram33_run0.bind (run row27758Orientation.signs 8 0xa085a065a08465747632759180915091))).map Grid.toRows)
private def box27758_5_gram33_run32 : Option (Grid 12) := box27758_5_gram33_run32Rows.map Grid.ofRows
private theorem box27758_5_gram33_run32_eq : (box27758_5_gram33_run0.bind (run row27758Orientation.signs 8 0xa085a065a08465747632759180915091)) = box27758_5_gram33_run32 := by decide +kernel

private theorem box27758_5_gram33_run : box27758_5_gram32_left.bind (run row27758Orientation.signs 40 0xa085a065a08465747632759180915091a061a450325095406540a1656094657497647364859352739053a062a0515341403132507620a495a16565946194609473647054819352734391509195419031) = box27758_5_gram33_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0xa085a065a08465747632759180915091a061a450325095406540a1656094657497647364859352739053a062a0515341403132507620a495a16565946194609473647054819352734391509195419031 box27758_5_gram33_run0_eq (box27758_5_gram33_run32_eq)

def box27758_5_gram33 : Tree 12 := .close 40 0xa085a065a08465747632759180915091a061a450325095406540a1656094657497647364859352739053a062a0515341403132507620a495a16565946194609473647054819352734391509195419031
private theorem box27758_5_gram33_checked : box27758_5_gram33.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram33_run (by decide +kernel)

private def box27758_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram32_right.bind (run row27758Orientation.signs 27 0x60a5a085a0846574a064a4507620609470548593a06270628091a06153414031a495a165659461946094819365434391509195419031))).map Grid.toRows)
private def box27758_5_gram34_run0 : Option (Grid 12) := box27758_5_gram34_run0Rows.map Grid.ofRows
private theorem box27758_5_gram34_run0_eq : (box27758_5_gram32_right.bind (run row27758Orientation.signs 27 0x60a5a085a0846574a064a4507620609470548593a06270628091a06153414031a495a165659461946094819365434391509195419031)) = box27758_5_gram34_run0 := by decide +kernel

private theorem box27758_5_gram34_run : box27758_5_gram32_right.bind (run row27758Orientation.signs 27 0x60a5a085a0846574a064a4507620609470548593a06270628091a06153414031a495a165659461946094819365434391509195419031) = box27758_5_gram34_run0 :=
  box27758_5_gram34_run0_eq

def box27758_5_gram34 : Tree 12 := .close 27 0x60a5a085a0846574a064a4507620609470548593a06270628091a06153414031a495a165659461946094819365434391509195419031
private theorem box27758_5_gram34_checked : box27758_5_gram34.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram34_run (by decide +kernel)

def box27758_5_gram32 : Tree 12 := .split 6 0x52a665747364762070626094 1 9 (117641444137511) box27758_5_gram33 box27758_5_gram34
private theorem box27758_5_gram32_checked : box27758_5_gram32.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram32_run box27758_5_gram32_left_eq box27758_5_gram32_right_eq box27758_5_gram33_checked box27758_5_gram34_checked

def box27758_5_gram30 : Tree 12 := .split 24 0x705475919764762070546094b58475848593905380918541534150414031823070948493819343918091509195419031 4 6 (-80538210389192) box27758_5_gram31 box27758_5_gram32
private theorem box27758_5_gram30_checked : box27758_5_gram30.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram30_run box27758_5_gram30_left_eq box27758_5_gram30_right_eq box27758_5_gram31_checked box27758_5_gram32_checked

def box27758_5_gram28 : Tree 12 := .split 0 0x0 1 9 (107823326977222) box27758_5_gram29 box27758_5_gram30
private theorem box27758_5_gram28_checked : box27758_5_gram28.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram28_run box27758_5_gram28_left_eq box27758_5_gram28_right_eq box27758_5_gram29_checked box27758_5_gram30_checked

def box27758_5_gram24 : Tree 12 := .split 1 0x8193 4 6 (-91944236588366) box27758_5_gram25 box27758_5_gram28
private theorem box27758_5_gram24_checked : box27758_5_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram24_run box27758_5_gram24_left_eq box27758_5_gram24_right_eq box27758_5_gram25_checked box27758_5_gram28_checked

def box27758_5_gram22 : Tree 12 := .split 0 0x0 1 9 (88187092656645) box27758_5_gram23 box27758_5_gram24
private theorem box27758_5_gram22_checked : box27758_5_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram22_run box27758_5_gram22_left_eq box27758_5_gram22_right_eq box27758_5_gram23_checked box27758_5_gram24_checked

private theorem box27758_5_gram35_run : box27758_5_gram21_right.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram21_right :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram21_right

private def box27758_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram21_right 0 0 1 9 (88187092656645) false).map Grid.toRows)
private def box27758_5_gram35_left : Option (Grid 12) := box27758_5_gram35_leftRows.map Grid.ofRows
private theorem box27758_5_gram35_left_eq : splitChild? row27758Orientation.signs box27758_5_gram21_right 0 0 1 9 (88187092656645) false = box27758_5_gram35_left := by decide +kernel

private def box27758_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram21_right 0 0 1 9 (88187092656645) true).map Grid.toRows)
private def box27758_5_gram35_right : Option (Grid 12) := box27758_5_gram35_rightRows.map Grid.ofRows
private theorem box27758_5_gram35_right_eq : splitChild? row27758Orientation.signs box27758_5_gram21_right 0 0 1 9 (88187092656645) true = box27758_5_gram35_right := by decide +kernel

private def box27758_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram35_left.bind (run row27758Orientation.signs 32 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a950325095402130521052a6a4956594a062759184914391809150919781a95095408193609391539053a062a051974153414031327073547054609390537591539143915091))).map Grid.toRows)
private def box27758_5_gram36_run0 : Option (Grid 12) := box27758_5_gram36_run0Rows.map Grid.ofRows
private theorem box27758_5_gram36_run0_eq : (box27758_5_gram35_left.bind (run row27758Orientation.signs 32 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a950325095402130521052a6a4956594a062759184914391809150919781a95095408193609391539053a062a051974153414031327073547054609390537591539143915091)) = box27758_5_gram36_run0 := by decide +kernel

private def box27758_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram36_run0.bind (run row27758Orientation.signs 25 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a95032509540))).map Grid.toRows)
private def box27758_5_gram36_run32 : Option (Grid 12) := box27758_5_gram36_run32Rows.map Grid.ofRows
private theorem box27758_5_gram36_run32_eq : (box27758_5_gram36_run0.bind (run row27758Orientation.signs 25 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a95032509540)) = box27758_5_gram36_run32 := by decide +kernel

private theorem box27758_5_gram36_run : box27758_5_gram35_left.bind (run row27758Orientation.signs 57 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a950325095402130521052a6a4956594a062759184914391809150919781a95095408193609391539053a062a051974153414031327073547054609390537591539143915091) = box27758_5_gram36_run32 :=
  run_from_eq row27758Orientation.signs 32 25 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a950325095402130521052a6a4956594a062759184914391809150919781a95095408193609391539053a062a051974153414031327073547054609390537591539143915091 box27758_5_gram36_run0_eq (box27758_5_gram36_run32_eq)

private def box27758_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram36_run32 0 0 4 6 (-46320131791668) false).map Grid.toRows)
private def box27758_5_gram36_left : Option (Grid 12) := box27758_5_gram36_leftRows.map Grid.ofRows
private theorem box27758_5_gram36_left_eq : splitChild? row27758Orientation.signs box27758_5_gram36_run32 0 0 4 6 (-46320131791668) false = box27758_5_gram36_left := by decide +kernel

private def box27758_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram36_run32 0 0 4 6 (-46320131791668) true).map Grid.toRows)
private def box27758_5_gram36_right : Option (Grid 12) := box27758_5_gram36_rightRows.map Grid.ofRows
private theorem box27758_5_gram36_right_eq : splitChild? row27758Orientation.signs box27758_5_gram36_run32 0 0 4 6 (-46320131791668) true = box27758_5_gram36_right := by decide +kernel

private def box27758_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram36_left.bind (run row27758Orientation.signs 18 0x85baa896b590a950b9a8a896a064b072a950a450a051a154a450a062a05186946094a154))).map Grid.toRows)
private def box27758_5_gram37_run0 : Option (Grid 12) := box27758_5_gram37_run0Rows.map Grid.ofRows
private theorem box27758_5_gram37_run0_eq : (box27758_5_gram36_left.bind (run row27758Orientation.signs 18 0x85baa896b590a950b9a8a896a064b072a950a450a051a154a450a062a05186946094a154)) = box27758_5_gram37_run0 := by decide +kernel

private theorem box27758_5_gram37_run : box27758_5_gram36_left.bind (run row27758Orientation.signs 18 0x85baa896b590a950b9a8a896a064b072a950a450a051a154a450a062a05186946094a154) = box27758_5_gram37_run0 :=
  box27758_5_gram37_run0_eq

def box27758_5_gram37 : Tree 12 := .close 18 0x85baa896b590a950b9a8a896a064b072a950a450a051a154a450a062a05186946094a154
private theorem box27758_5_gram37_checked : box27758_5_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram37_run (by decide +kernel)

private def box27758_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram36_right.bind (run row27758Orientation.signs 32 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296736452732173a0527632a9509250325021305210a296736452737632a051a950925032502130521052a6a986869465947364a15476424281a450325021305210))).map Grid.toRows)
private def box27758_5_gram38_run0 : Option (Grid 12) := box27758_5_gram38_run0Rows.map Grid.ofRows
private theorem box27758_5_gram38_run0_eq : (box27758_5_gram36_right.bind (run row27758Orientation.signs 32 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296736452732173a0527632a9509250325021305210a296736452737632a051a950925032502130521052a6a986869465947364a15476424281a450325021305210)) = box27758_5_gram38_run0 := by decide +kernel

private def box27758_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram38_run0.bind (run row27758Orientation.signs 28 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296))).map Grid.toRows)
private def box27758_5_gram38_run32 : Option (Grid 12) := box27758_5_gram38_run32Rows.map Grid.ofRows
private theorem box27758_5_gram38_run32_eq : (box27758_5_gram38_run0.bind (run row27758Orientation.signs 28 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296)) = box27758_5_gram38_run32 := by decide +kernel

private theorem box27758_5_gram38_run : box27758_5_gram36_right.bind (run row27758Orientation.signs 60 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296736452732173a0527632a9509250325021305210a296736452737632a051a950925032502130521052a6a986869465947364a15476424281a450325021305210) = box27758_5_gram38_run32 :=
  run_from_eq row27758Orientation.signs 32 28 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296736452732173a0527632a9509250325021305210a296736452737632a051a950925032502130521052a6a986869465947364a15476424281a450325021305210 box27758_5_gram38_run0_eq (box27758_5_gram38_run32_eq)

def box27758_5_gram38 : Tree 12 := .close 60 0xa382a352325052a8a896a296829682a5a86452a35273a263a9539253a382a852a3525231a390a4509250325021305210a398a896a2968296736452732173a0527632a9509250325021305210a296736452737632a051a950925032502130521052a6a986869465947364a15476424281a450325021305210
private theorem box27758_5_gram38_checked : box27758_5_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram38_run (by decide +kernel)

def box27758_5_gram36 : Tree 12 := .split 57 0xa0625091a05132509540823021307320521052a6a896a49586946594a1547054859360939153905353414031a950325095402130521052a6a4956594a062759184914391809150919781a95095408193609391539053a062a051974153414031327073547054609390537591539143915091 4 6 (-46320131791668) box27758_5_gram37 box27758_5_gram38
private theorem box27758_5_gram36_checked : box27758_5_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram36_run box27758_5_gram36_left_eq box27758_5_gram36_right_eq box27758_5_gram37_checked box27758_5_gram38_checked

private def box27758_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram35_right.bind (run row27758Orientation.signs 2 0x61934391))).map Grid.toRows)
private def box27758_5_gram39_run0 : Option (Grid 12) := box27758_5_gram39_run0Rows.map Grid.ofRows
private theorem box27758_5_gram39_run0_eq : (box27758_5_gram35_right.bind (run row27758Orientation.signs 2 0x61934391)) = box27758_5_gram39_run0 := by decide +kernel

private theorem box27758_5_gram39_run : box27758_5_gram35_right.bind (run row27758Orientation.signs 2 0x61934391) = box27758_5_gram39_run0 :=
  box27758_5_gram39_run0_eq

private def box27758_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram39_run0 0 0 4 6 (-46320131791668) false).map Grid.toRows)
private def box27758_5_gram39_left : Option (Grid 12) := box27758_5_gram39_leftRows.map Grid.ofRows
private theorem box27758_5_gram39_left_eq : splitChild? row27758Orientation.signs box27758_5_gram39_run0 0 0 4 6 (-46320131791668) false = box27758_5_gram39_left := by decide +kernel

private def box27758_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram39_run0 0 0 4 6 (-46320131791668) true).map Grid.toRows)
private def box27758_5_gram39_right : Option (Grid 12) := box27758_5_gram39_rightRows.map Grid.ofRows
private theorem box27758_5_gram39_right_eq : splitChild? row27758Orientation.signs box27758_5_gram39_run0 0 0 4 6 (-46320131791668) true = box27758_5_gram39_right := by decide +kernel

private theorem box27758_5_gram40_run : box27758_5_gram39_left.bind (run row27758Orientation.signs 0 0x0) = box27758_5_gram39_left :=
  run_from_zero row27758Orientation.signs 0 box27758_5_gram39_left

private def box27758_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram39_left 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27758_5_gram40_left : Option (Grid 12) := box27758_5_gram40_leftRows.map Grid.ofRows
private theorem box27758_5_gram40_left_eq : splitChild? row27758Orientation.signs box27758_5_gram39_left 0 0 1 9 (107823326977222) false = box27758_5_gram40_left := by decide +kernel

private def box27758_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram39_left 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27758_5_gram40_right : Option (Grid 12) := box27758_5_gram40_rightRows.map Grid.ofRows
private theorem box27758_5_gram40_right_eq : splitChild? row27758Orientation.signs box27758_5_gram39_left 0 0 1 9 (107823326977222) true = box27758_5_gram40_right := by decide +kernel

private def box27758_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram40_left.bind (run row27758Orientation.signs 32 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a4959764736465402130762070946094705485939053759180913250954052a69764654076206094705465939053759184919781534140315210619481934391509197419541))).map Grid.toRows)
private def box27758_5_gram41_run0 : Option (Grid 12) := box27758_5_gram41_run0Rows.map Grid.ofRows
private theorem box27758_5_gram41_run0_eq : (box27758_5_gram40_left.bind (run row27758Orientation.signs 32 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a4959764736465402130762070946094705485939053759180913250954052a69764654076206094705465939053759184919781534140315210619481934391509197419541)) = box27758_5_gram41_run0 := by decide +kernel

private def box27758_5_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram41_run0.bind (run row27758Orientation.signs 32 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a49597647364))).map Grid.toRows)
private def box27758_5_gram41_run32 : Option (Grid 12) := box27758_5_gram41_run32Rows.map Grid.ofRows
private theorem box27758_5_gram41_run32_eq : (box27758_5_gram41_run0.bind (run row27758Orientation.signs 32 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a49597647364)) = box27758_5_gram41_run32 := by decide +kernel

private def box27758_5_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram41_run32.bind (run row27758Orientation.signs 32 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a1657194657473645273526376327591))).map Grid.toRows)
private def box27758_5_gram41_run64 : Option (Grid 12) := box27758_5_gram41_run64Rows.map Grid.ofRows
private theorem box27758_5_gram41_run64_eq : (box27758_5_gram41_run32.bind (run row27758Orientation.signs 32 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a1657194657473645273526376327591)) = box27758_5_gram41_run64 := by decide +kernel

private def box27758_5_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram41_run64.bind (run row27758Orientation.signs 12 0x53a2a3828250325085baa39852a6a896a2968296a98686a5))).map Grid.toRows)
private def box27758_5_gram41_run96 : Option (Grid 12) := box27758_5_gram41_run96Rows.map Grid.ofRows
private theorem box27758_5_gram41_run96_eq : (box27758_5_gram41_run64.bind (run row27758Orientation.signs 12 0x53a2a3828250325085baa39852a6a896a2968296a98686a5)) = box27758_5_gram41_run96 := by decide +kernel

private theorem box27758_5_gram41_run : box27758_5_gram40_left.bind (run row27758Orientation.signs 108 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a4959764736465402130762070946094705485939053759180913250954052a69764654076206094705465939053759184919781534140315210619481934391509197419541) = box27758_5_gram41_run96 :=
  run_from_eq row27758Orientation.signs 32 76 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a4959764736465402130762070946094705485939053759180913250954052a69764654076206094705465939053759184919781534140315210619481934391509197419541 box27758_5_gram41_run0_eq (run_from_eq row27758Orientation.signs 32 44 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a49597647364 box27758_5_gram41_run32_eq (run_from_eq row27758Orientation.signs 32 12 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a1657194657473645273526376327591 box27758_5_gram41_run64_eq (box27758_5_gram41_run96_eq)))

def box27758_5_gram41 : Tree 12 := .close 108 0x53a2a3828250325085baa39852a6a896a2968296a98686a5657492537632b532a841a950a4503250b28752a682968695a165657487647364526392537632a0518741325061988695a16571946574736452735263763275913250619886956574976473645273526376327591325071949764736452735263a0627632325052735263759180918541849032509540521052a6a4959764736465402130762070946094705485939053759180913250954052a69764654076206094705465939053759184919781534140315210619481934391509197419541
private theorem box27758_5_gram41_checked : box27758_5_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram40_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram41_run (by decide +kernel)

private def box27758_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram40_right.bind (run row27758Orientation.signs 18 0xa062a895609485936593905380918741854153414031a495849381934391509195419031))).map Grid.toRows)
private def box27758_5_gram42_run0 : Option (Grid 12) := box27758_5_gram42_run0Rows.map Grid.ofRows
private theorem box27758_5_gram42_run0_eq : (box27758_5_gram40_right.bind (run row27758Orientation.signs 18 0xa062a895609485936593905380918741854153414031a495849381934391509195419031)) = box27758_5_gram42_run0 := by decide +kernel

private theorem box27758_5_gram42_run : box27758_5_gram40_right.bind (run row27758Orientation.signs 18 0xa062a895609485936593905380918741854153414031a495849381934391509195419031) = box27758_5_gram42_run0 :=
  box27758_5_gram42_run0_eq

private def box27758_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram42_run0 0 0 4 6 (-57726157990843) false).map Grid.toRows)
private def box27758_5_gram42_left : Option (Grid 12) := box27758_5_gram42_leftRows.map Grid.ofRows
private theorem box27758_5_gram42_left_eq : splitChild? row27758Orientation.signs box27758_5_gram42_run0 0 0 4 6 (-57726157990843) false = box27758_5_gram42_left := by decide +kernel

private def box27758_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram42_run0 0 0 4 6 (-57726157990843) true).map Grid.toRows)
private def box27758_5_gram42_right : Option (Grid 12) := box27758_5_gram42_rightRows.map Grid.ofRows
private theorem box27758_5_gram42_right_eq : splitChild? row27758Orientation.signs box27758_5_gram42_run0 0 0 4 6 (-57726157990843) true = box27758_5_gram42_right := by decide +kernel

private def box27758_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram42_left.bind (run row27758Orientation.signs 16 0x41a5a184a460a450a085a084a841a450a061a1656593a0626540639461946094))).map Grid.toRows)
private def box27758_5_gram43_run0 : Option (Grid 12) := box27758_5_gram43_run0Rows.map Grid.ofRows
private theorem box27758_5_gram43_run0_eq : (box27758_5_gram42_left.bind (run row27758Orientation.signs 16 0x41a5a184a460a450a085a084a841a450a061a1656593a0626540639461946094)) = box27758_5_gram43_run0 := by decide +kernel

private theorem box27758_5_gram43_run : box27758_5_gram42_left.bind (run row27758Orientation.signs 16 0x41a5a184a460a450a085a084a841a450a061a1656593a0626540639461946094) = box27758_5_gram43_run0 :=
  box27758_5_gram43_run0_eq

def box27758_5_gram43 : Tree 12 := .close 16 0x41a5a184a460a450a085a084a841a450a061a1656593a0626540639461946094
private theorem box27758_5_gram43_checked : box27758_5_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram42_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram43_run (by decide +kernel)

private def box27758_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram42_right.bind (run row27758Orientation.signs 27 0xa084a0548053a062a481a8618451a841a45085a6a486a1658694609465938493a871a061403165404396a16563946194609461846540))).map Grid.toRows)
private def box27758_5_gram44_run0 : Option (Grid 12) := box27758_5_gram44_run0Rows.map Grid.ofRows
private theorem box27758_5_gram44_run0_eq : (box27758_5_gram42_right.bind (run row27758Orientation.signs 27 0xa084a0548053a062a481a8618451a841a45085a6a486a1658694609465938493a871a061403165404396a16563946194609461846540)) = box27758_5_gram44_run0 := by decide +kernel

private theorem box27758_5_gram44_run : box27758_5_gram42_right.bind (run row27758Orientation.signs 27 0xa084a0548053a062a481a8618451a841a45085a6a486a1658694609465938493a871a061403165404396a16563946194609461846540) = box27758_5_gram44_run0 :=
  box27758_5_gram44_run0_eq

def box27758_5_gram44 : Tree 12 := .close 27 0xa084a0548053a062a481a8618451a841a45085a6a486a1658694609465938493a871a061403165404396a16563946194609461846540
private theorem box27758_5_gram44_checked : box27758_5_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram44_run (by decide +kernel)

def box27758_5_gram42 : Tree 12 := .split 18 0xa062a895609485936593905380918741854153414031a495849381934391509195419031 4 6 (-57726157990843) box27758_5_gram43 box27758_5_gram44
private theorem box27758_5_gram42_checked : box27758_5_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram42_run box27758_5_gram42_left_eq box27758_5_gram42_right_eq box27758_5_gram43_checked box27758_5_gram44_checked

def box27758_5_gram40 : Tree 12 := .split 0 0x0 1 9 (107823326977222) box27758_5_gram41 box27758_5_gram42
private theorem box27758_5_gram40_checked : box27758_5_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram39_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram40_run box27758_5_gram40_left_eq box27758_5_gram40_right_eq box27758_5_gram41_checked box27758_5_gram42_checked

private def box27758_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram39_right.bind (run row27758Orientation.signs 5 0x60946593534140314396))).map Grid.toRows)
private def box27758_5_gram45_run0 : Option (Grid 12) := box27758_5_gram45_run0Rows.map Grid.ofRows
private theorem box27758_5_gram45_run0_eq : (box27758_5_gram39_right.bind (run row27758Orientation.signs 5 0x60946593534140314396)) = box27758_5_gram45_run0 := by decide +kernel

private theorem box27758_5_gram45_run : box27758_5_gram39_right.bind (run row27758Orientation.signs 5 0x60946593534140314396) = box27758_5_gram45_run0 :=
  box27758_5_gram45_run0_eq

private def box27758_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram45_run0 0 0 1 9 (107823326977222) false).map Grid.toRows)
private def box27758_5_gram45_left : Option (Grid 12) := box27758_5_gram45_leftRows.map Grid.ofRows
private theorem box27758_5_gram45_left_eq : splitChild? row27758Orientation.signs box27758_5_gram45_run0 0 0 1 9 (107823326977222) false = box27758_5_gram45_left := by decide +kernel

private def box27758_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_5_gram45_run0 0 0 1 9 (107823326977222) true).map Grid.toRows)
private def box27758_5_gram45_right : Option (Grid 12) := box27758_5_gram45_rightRows.map Grid.ofRows
private theorem box27758_5_gram45_right_eq : splitChild? row27758Orientation.signs box27758_5_gram45_run0 0 0 1 9 (107823326977222) true = box27758_5_gram45_right := by decide +kernel

private def box27758_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram45_left.bind (run row27758Orientation.signs 32 0x85a2a85285a6a896a296829685935263a95092503250954052a6526392539053a062a061325095406540a165609461846593526360535341403165405210619886948493819343915091))).map Grid.toRows)
private def box27758_5_gram46_run0 : Option (Grid 12) := box27758_5_gram46_run0Rows.map Grid.ofRows
private theorem box27758_5_gram46_run0_eq : (box27758_5_gram45_left.bind (run row27758Orientation.signs 32 0x85a2a85285a6a896a296829685935263a95092503250954052a6526392539053a062a061325095406540a165609461846593526360535341403165405210619886948493819343915091)) = box27758_5_gram46_run0 := by decide +kernel

private def box27758_5_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram46_run0.bind (run row27758Orientation.signs 5 0x85a2a85285a6a896a296))).map Grid.toRows)
private def box27758_5_gram46_run32 : Option (Grid 12) := box27758_5_gram46_run32Rows.map Grid.ofRows
private theorem box27758_5_gram46_run32_eq : (box27758_5_gram46_run0.bind (run row27758Orientation.signs 5 0x85a2a85285a6a896a296)) = box27758_5_gram46_run32 := by decide +kernel

private theorem box27758_5_gram46_run : box27758_5_gram45_left.bind (run row27758Orientation.signs 37 0x85a2a85285a6a896a296829685935263a95092503250954052a6526392539053a062a061325095406540a165609461846593526360535341403165405210619886948493819343915091) = box27758_5_gram46_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0x85a2a85285a6a896a296829685935263a95092503250954052a6526392539053a062a061325095406540a165609461846593526360535341403165405210619886948493819343915091 box27758_5_gram46_run0_eq (box27758_5_gram46_run32_eq)

def box27758_5_gram46 : Tree 12 := .close 37 0x85a2a85285a6a896a296829685935263a95092503250954052a6526392539053a062a061325095406540a165609461846593526360535341403165405210619886948493819343915091
private theorem box27758_5_gram46_checked : box27758_5_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram45_left = true :=
  Tree.checkToFrom_close_eq box27758_5_gram46_run (by decide +kernel)

private def box27758_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_5_gram45_right.bind (run row27758Orientation.signs 17 0x90549583905353415041403185a6a896439686946394659384936543539143919541))).map Grid.toRows)
private def box27758_5_gram47_run0 : Option (Grid 12) := box27758_5_gram47_run0Rows.map Grid.ofRows
private theorem box27758_5_gram47_run0_eq : (box27758_5_gram45_right.bind (run row27758Orientation.signs 17 0x90549583905353415041403185a6a896439686946394659384936543539143919541)) = box27758_5_gram47_run0 := by decide +kernel

private theorem box27758_5_gram47_run : box27758_5_gram45_right.bind (run row27758Orientation.signs 17 0x90549583905353415041403185a6a896439686946394659384936543539143919541) = box27758_5_gram47_run0 :=
  box27758_5_gram47_run0_eq

def box27758_5_gram47 : Tree 12 := .close 17 0x90549583905353415041403185a6a896439686946394659384936543539143919541
private theorem box27758_5_gram47_checked : box27758_5_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box27758_5_gram47_run (by decide +kernel)

def box27758_5_gram45 : Tree 12 := .split 5 0x60946593534140314396 1 9 (107823326977222) box27758_5_gram46 box27758_5_gram47
private theorem box27758_5_gram45_checked : box27758_5_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram45_run box27758_5_gram45_left_eq box27758_5_gram45_right_eq box27758_5_gram46_checked box27758_5_gram47_checked

def box27758_5_gram39 : Tree 12 := .split 2 0x61934391 4 6 (-46320131791668) box27758_5_gram40 box27758_5_gram45
private theorem box27758_5_gram39_checked : box27758_5_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram39_run box27758_5_gram39_left_eq box27758_5_gram39_right_eq box27758_5_gram40_checked box27758_5_gram45_checked

def box27758_5_gram35 : Tree 12 := .split 0 0x0 1 9 (88187092656645) box27758_5_gram36 box27758_5_gram39
private theorem box27758_5_gram35_checked : box27758_5_gram35.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box27758_5_gram35_run box27758_5_gram35_left_eq box27758_5_gram35_right_eq box27758_5_gram36_checked box27758_5_gram39_checked

def box27758_5_gram21 : Tree 12 := .split 4 0x9540905395405091 4 6 (-69132184190017) box27758_5_gram22 box27758_5_gram35
theorem box27758_5_gram21_checked : box27758_5_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27758_5_gram21_run box27758_5_gram21_left_eq box27758_5_gram21_right_eq box27758_5_gram22_checked box27758_5_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
