module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box08.Bounds

/-! # Gram checks for row 27970 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_8_gram3_run : box27970_8_gram2_left.bind (run row27970Orientation.signs 0 0x0) = box27970_8_gram2_left :=
  run_from_zero row27970Orientation.signs 0 box27970_8_gram2_left

private def box27970_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram2_left 0 0 1 11 (47107688760818) false).map Grid.toRows)
private def box27970_8_gram3_left : Option (Grid 12) := box27970_8_gram3_leftRows.map Grid.ofRows
private theorem box27970_8_gram3_left_eq : splitChild? row27970Orientation.signs box27970_8_gram2_left 0 0 1 11 (47107688760818) false = box27970_8_gram3_left := by decide +kernel

private def box27970_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram2_left 0 0 1 11 (47107688760818) true).map Grid.toRows)
private def box27970_8_gram3_right : Option (Grid 12) := box27970_8_gram3_rightRows.map Grid.ofRows
private theorem box27970_8_gram3_right_eq : splitChild? row27970Orientation.signs box27970_8_gram2_left 0 0 1 11 (47107688760818) true = box27970_8_gram3_right := by decide +kernel

private def box27970_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram3_left.bind (run row27970Orientation.signs 1 0x63a9))).map Grid.toRows)
private def box27970_8_gram4_run0 : Option (Grid 12) := box27970_8_gram4_run0Rows.map Grid.ofRows
private theorem box27970_8_gram4_run0_eq : (box27970_8_gram3_left.bind (run row27970Orientation.signs 1 0x63a9)) = box27970_8_gram4_run0 := by decide +kernel

private theorem box27970_8_gram4_run : box27970_8_gram3_left.bind (run row27970Orientation.signs 1 0x63a9) = box27970_8_gram4_run0 :=
  box27970_8_gram4_run0_eq

private def box27970_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram4_run0 0 0 3 11 (-184002584813056) false).map Grid.toRows)
private def box27970_8_gram4_left : Option (Grid 12) := box27970_8_gram4_leftRows.map Grid.ofRows
private theorem box27970_8_gram4_left_eq : splitChild? row27970Orientation.signs box27970_8_gram4_run0 0 0 3 11 (-184002584813056) false = box27970_8_gram4_left := by decide +kernel

private def box27970_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram4_run0 0 0 3 11 (-184002584813056) true).map Grid.toRows)
private def box27970_8_gram4_right : Option (Grid 12) := box27970_8_gram4_rightRows.map Grid.ofRows
private theorem box27970_8_gram4_right_eq : splitChild? row27970Orientation.signs box27970_8_gram4_run0 0 0 3 11 (-184002584813056) true = box27970_8_gram4_right := by decide +kernel

private def box27970_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram4_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_8_gram5_run0 : Option (Grid 12) := box27970_8_gram5_run0Rows.map Grid.ofRows
private theorem box27970_8_gram5_run0_eq : (box27970_8_gram4_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_8_gram5_run0 := by decide +kernel

private theorem box27970_8_gram5_run : box27970_8_gram4_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_8_gram5_run0 :=
  box27970_8_gram5_run0_eq

def box27970_8_gram5 : Tree 12 := .close 1 0xb031
private theorem box27970_8_gram5_checked : box27970_8_gram5.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram5_run (by decide +kernel)

private def box27970_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram4_right.bind (run row27970Orientation.signs 11 0xb27373b8b78181939183b083809198b352b391b361b3))).map Grid.toRows)
private def box27970_8_gram6_run0 : Option (Grid 12) := box27970_8_gram6_run0Rows.map Grid.ofRows
private theorem box27970_8_gram6_run0_eq : (box27970_8_gram4_right.bind (run row27970Orientation.signs 11 0xb27373b8b78181939183b083809198b352b391b361b3)) = box27970_8_gram6_run0 := by decide +kernel

private theorem box27970_8_gram6_run : box27970_8_gram4_right.bind (run row27970Orientation.signs 11 0xb27373b8b78181939183b083809198b352b391b361b3) = box27970_8_gram6_run0 :=
  box27970_8_gram6_run0_eq

private def box27970_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram6_run0 0 0 1 11 (34669361579455) false).map Grid.toRows)
private def box27970_8_gram6_left : Option (Grid 12) := box27970_8_gram6_leftRows.map Grid.ofRows
private theorem box27970_8_gram6_left_eq : splitChild? row27970Orientation.signs box27970_8_gram6_run0 0 0 1 11 (34669361579455) false = box27970_8_gram6_left := by decide +kernel

private def box27970_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram6_run0 0 0 1 11 (34669361579455) true).map Grid.toRows)
private def box27970_8_gram6_right : Option (Grid 12) := box27970_8_gram6_rightRows.map Grid.ofRows
private theorem box27970_8_gram6_right_eq : splitChild? row27970Orientation.signs box27970_8_gram6_run0 0 0 1 11 (34669361579455) true = box27970_8_gram6_right := by decide +kernel

private def box27970_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram6_left.bind (run row27970Orientation.signs 32 0x63b9a3b9ba7461b375a3ba53b78196baa3b963b971b461b4ba74ba53b78196baa3b971b4ba74ba53a75375b164b1b781a3b971b4ba74ba53a75375b1b78173b871b484b153b180b1b781b451b031))).map Grid.toRows)
private def box27970_8_gram7_run0 : Option (Grid 12) := box27970_8_gram7_run0Rows.map Grid.ofRows
private theorem box27970_8_gram7_run0_eq : (box27970_8_gram6_left.bind (run row27970Orientation.signs 32 0x63b9a3b9ba7461b375a3ba53b78196baa3b963b971b461b4ba74ba53b78196baa3b971b4ba74ba53a75375b164b1b781a3b971b4ba74ba53a75375b1b78173b871b484b153b180b1b781b451b031)) = box27970_8_gram7_run0 := by decide +kernel

private def box27970_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram7_run0.bind (run row27970Orientation.signs 7 0x63b9a3b9ba7461b375a3ba53b781))).map Grid.toRows)
private def box27970_8_gram7_run32 : Option (Grid 12) := box27970_8_gram7_run32Rows.map Grid.ofRows
private theorem box27970_8_gram7_run32_eq : (box27970_8_gram7_run0.bind (run row27970Orientation.signs 7 0x63b9a3b9ba7461b375a3ba53b781)) = box27970_8_gram7_run32 := by decide +kernel

private theorem box27970_8_gram7_run : box27970_8_gram6_left.bind (run row27970Orientation.signs 39 0x63b9a3b9ba7461b375a3ba53b78196baa3b963b971b461b4ba74ba53b78196baa3b971b4ba74ba53a75375b164b1b781a3b971b4ba74ba53a75375b1b78173b871b484b153b180b1b781b451b031) = box27970_8_gram7_run32 :=
  run_from_eq row27970Orientation.signs 32 7 0x63b9a3b9ba7461b375a3ba53b78196baa3b963b971b461b4ba74ba53b78196baa3b971b4ba74ba53a75375b164b1b781a3b971b4ba74ba53a75375b1b78173b871b484b153b180b1b781b451b031 box27970_8_gram7_run0_eq (box27970_8_gram7_run32_eq)

private def box27970_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram7_run32 0 0 3 11 (-172447474069130) false).map Grid.toRows)
private def box27970_8_gram7_left : Option (Grid 12) := box27970_8_gram7_leftRows.map Grid.ofRows
private theorem box27970_8_gram7_left_eq : splitChild? row27970Orientation.signs box27970_8_gram7_run32 0 0 3 11 (-172447474069130) false = box27970_8_gram7_left := by decide +kernel

private def box27970_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_8_gram7_run32 0 0 3 11 (-172447474069130) true).map Grid.toRows)
private def box27970_8_gram7_right : Option (Grid 12) := box27970_8_gram7_rightRows.map Grid.ofRows
private theorem box27970_8_gram7_right_eq : splitChild? row27970Orientation.signs box27970_8_gram7_run32 0 0 3 11 (-172447474069130) true = box27970_8_gram7_right := by decide +kernel

private def box27970_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram7_left.bind (run row27970Orientation.signs 24 0xb1a7a187a1b6a895a7b4a874a574715498b395b385b375b381b361b375a385638463ba53a75364b173b163b153b143b1))).map Grid.toRows)
private def box27970_8_gram8_run0 : Option (Grid 12) := box27970_8_gram8_run0Rows.map Grid.ofRows
private theorem box27970_8_gram8_run0_eq : (box27970_8_gram7_left.bind (run row27970Orientation.signs 24 0xb1a7a187a1b6a895a7b4a874a574715498b395b385b375b381b361b375a385638463ba53a75364b173b163b153b143b1)) = box27970_8_gram8_run0 := by decide +kernel

private theorem box27970_8_gram8_run : box27970_8_gram7_left.bind (run row27970Orientation.signs 24 0xb1a7a187a1b6a895a7b4a874a574715498b395b385b375b381b361b375a385638463ba53a75364b173b163b153b143b1) = box27970_8_gram8_run0 :=
  box27970_8_gram8_run0_eq

def box27970_8_gram8 : Tree 12 := .close 24 0xb1a7a187a1b6a895a7b4a874a574715498b395b385b375b381b361b375a385638463ba53a75364b173b163b153b143b1
private theorem box27970_8_gram8_checked : box27970_8_gram8.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box27970_8_gram8_run (by decide +kernel)

private def box27970_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram7_right.bind (run row27970Orientation.signs 31 0x913090b6b083908360838063607286b176b161b0631063b961b3819360836072706276b170b196ba63b960b963b461b498b391b361b3b083ba5364b143b1))).map Grid.toRows)
private def box27970_8_gram9_run0 : Option (Grid 12) := box27970_8_gram9_run0Rows.map Grid.ofRows
private theorem box27970_8_gram9_run0_eq : (box27970_8_gram7_right.bind (run row27970Orientation.signs 31 0x913090b6b083908360838063607286b176b161b0631063b961b3819360836072706276b170b196ba63b960b963b461b498b391b361b3b083ba5364b143b1)) = box27970_8_gram9_run0 := by decide +kernel

private theorem box27970_8_gram9_run : box27970_8_gram7_right.bind (run row27970Orientation.signs 31 0x913090b6b083908360838063607286b176b161b0631063b961b3819360836072706276b170b196ba63b960b963b461b498b391b361b3b083ba5364b143b1) = box27970_8_gram9_run0 :=
  box27970_8_gram9_run0_eq

def box27970_8_gram9 : Tree 12 := .close 31 0x913090b6b083908360838063607286b176b161b0631063b961b3819360836072706276b170b196ba63b960b963b461b498b391b361b3b083ba5364b143b1
private theorem box27970_8_gram9_checked : box27970_8_gram9.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram9_run (by decide +kernel)

def box27970_8_gram7 : Tree 12 := .split 39 0x63b9a3b9ba7461b375a3ba53b78196baa3b963b971b461b4ba74ba53b78196baa3b971b4ba74ba53a75375b164b1b781a3b971b4ba74ba53a75375b1b78173b871b484b153b180b1b781b451b031 3 11 (-172447474069130) box27970_8_gram8 box27970_8_gram9
private theorem box27970_8_gram7_checked : box27970_8_gram7.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram7_run box27970_8_gram7_left_eq box27970_8_gram7_right_eq box27970_8_gram8_checked box27970_8_gram9_checked

private def box27970_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram6_right.bind (run row27970Orientation.signs 32 0xa062a2b1b261ba3121b02130a3b961b9a0b960b961b4a194ba7491b3b083ba53a75396b175b164b1b7819681b34194b0325052406198a395a09571b461b491b3905360b264b153b143b180b150b140b1b451b031))).map Grid.toRows)
private def box27970_8_gram10_run0 : Option (Grid 12) := box27970_8_gram10_run0Rows.map Grid.ofRows
private theorem box27970_8_gram10_run0_eq : (box27970_8_gram6_right.bind (run row27970Orientation.signs 32 0xa062a2b1b261ba3121b02130a3b961b9a0b960b961b4a194ba7491b3b083ba53a75396b175b164b1b7819681b34194b0325052406198a395a09571b461b491b3905360b264b153b143b180b150b140b1b451b031)) = box27970_8_gram10_run0 := by decide +kernel

private def box27970_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram10_run0.bind (run row27970Orientation.signs 10 0xa062a2b1b261ba3121b02130a3b961b9a0b960b9))).map Grid.toRows)
private def box27970_8_gram10_run32 : Option (Grid 12) := box27970_8_gram10_run32Rows.map Grid.ofRows
private theorem box27970_8_gram10_run32_eq : (box27970_8_gram10_run0.bind (run row27970Orientation.signs 10 0xa062a2b1b261ba3121b02130a3b961b9a0b960b9)) = box27970_8_gram10_run32 := by decide +kernel

private theorem box27970_8_gram10_run : box27970_8_gram6_right.bind (run row27970Orientation.signs 42 0xa062a2b1b261ba3121b02130a3b961b9a0b960b961b4a194ba7491b3b083ba53a75396b175b164b1b7819681b34194b0325052406198a395a09571b461b491b3905360b264b153b143b180b150b140b1b451b031) = box27970_8_gram10_run32 :=
  run_from_eq row27970Orientation.signs 32 10 0xa062a2b1b261ba3121b02130a3b961b9a0b960b961b4a194ba7491b3b083ba53a75396b175b164b1b7819681b34194b0325052406198a395a09571b461b491b3905360b264b153b143b180b150b140b1b451b031 box27970_8_gram10_run0_eq (box27970_8_gram10_run32_eq)

def box27970_8_gram10 : Tree 12 := .close 42 0xa062a2b1b261ba3121b02130a3b961b9a0b960b961b4a194ba7491b3b083ba53a75396b175b164b1b7819681b34194b0325052406198a395a09571b461b491b3905360b264b153b143b180b150b140b1b451b031
private theorem box27970_8_gram10_checked : box27970_8_gram10.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram10_run (by decide +kernel)

def box27970_8_gram6 : Tree 12 := .split 11 0xb27373b8b78181939183b083809198b352b391b361b3 1 11 (34669361579455) box27970_8_gram7 box27970_8_gram10
private theorem box27970_8_gram6_checked : box27970_8_gram6.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27970_8_gram6_run box27970_8_gram6_left_eq box27970_8_gram6_right_eq box27970_8_gram7_checked box27970_8_gram10_checked

def box27970_8_gram4 : Tree 12 := .split 1 0x63a9 3 11 (-184002584813056) box27970_8_gram5 box27970_8_gram6
private theorem box27970_8_gram4_checked : box27970_8_gram4.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram4_run box27970_8_gram4_left_eq box27970_8_gram4_right_eq box27970_8_gram5_checked box27970_8_gram6_checked

private def box27970_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_8_gram3_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_8_gram11_run0 : Option (Grid 12) := box27970_8_gram11_run0Rows.map Grid.ofRows
private theorem box27970_8_gram11_run0_eq : (box27970_8_gram3_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_8_gram11_run0 := by decide +kernel

private theorem box27970_8_gram11_run : box27970_8_gram3_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_8_gram11_run0 :=
  box27970_8_gram11_run0_eq

def box27970_8_gram11 : Tree 12 := .close 1 0xb031
private theorem box27970_8_gram11_checked : box27970_8_gram11.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box27970_8_gram11_run (by decide +kernel)

def box27970_8_gram3 : Tree 12 := .split 0 0x0 1 11 (47107688760818) box27970_8_gram4 box27970_8_gram11
theorem box27970_8_gram3_checked : box27970_8_gram3.checkToFrom row27970Orientation.signs (fun _ => false) box27970_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27970_8_gram3_run box27970_8_gram3_left_eq box27970_8_gram3_right_eq box27970_8_gram4_checked box27970_8_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
