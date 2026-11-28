module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27789Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27789 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27789_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27789Pattern row27789Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27789_0_start : Option (Grid 12) := box27789_0_startRows.map Grid.ofRows
private theorem box27789_0_start_eq : (some (angleStart row27789Pattern row27789Cuts (203787883138514, 204157319045446))) = box27789_0_start := by decide +kernel

private def box27789_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_start.bind (run row27789Orientation.signs 12 0xb29692b6b29692b6b29661b892b6a395a1756184a093b041))).map Grid.toRows)
private def box27789_0_gram0_run0 : Option (Grid 12) := box27789_0_gram0_run0Rows.map Grid.ofRows
private theorem box27789_0_gram0_run0_eq : (box27789_0_start.bind (run row27789Orientation.signs 12 0xb29692b6b29692b6b29661b892b6a395a1756184a093b041)) = box27789_0_gram0_run0 := by decide +kernel

private theorem box27789_0_gram0_run : box27789_0_start.bind (run row27789Orientation.signs 12 0xb29692b6b29692b6b29661b892b6a395a1756184a093b041) = box27789_0_gram0_run0 :=
  box27789_0_gram0_run0_eq

private def box27789_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram0_run0 0 0 1 10 (124298901499677) false).map Grid.toRows)
private def box27789_0_gram0_left : Option (Grid 12) := box27789_0_gram0_leftRows.map Grid.ofRows
private theorem box27789_0_gram0_left_eq : splitChild? row27789Orientation.signs box27789_0_gram0_run0 0 0 1 10 (124298901499677) false = box27789_0_gram0_left := by decide +kernel

private def box27789_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram0_run0 0 0 1 10 (124298901499677) true).map Grid.toRows)
private def box27789_0_gram0_right : Option (Grid 12) := box27789_0_gram0_rightRows.map Grid.ofRows
private theorem box27789_0_gram0_right_eq : splitChild? row27789Orientation.signs box27789_0_gram0_run0 0 0 1 10 (124298901499677) true = box27789_0_gram0_right := by decide +kernel

private def box27789_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram0_left.bind (run row27789Orientation.signs 5 0x7395709497a191a591a4))).map Grid.toRows)
private def box27789_0_gram1_run0 : Option (Grid 12) := box27789_0_gram1_run0Rows.map Grid.ofRows
private theorem box27789_0_gram1_run0_eq : (box27789_0_gram0_left.bind (run row27789Orientation.signs 5 0x7395709497a191a591a4)) = box27789_0_gram1_run0 := by decide +kernel

private theorem box27789_0_gram1_run : box27789_0_gram0_left.bind (run row27789Orientation.signs 5 0x7395709497a191a591a4) = box27789_0_gram1_run0 :=
  box27789_0_gram1_run0_eq

private def box27789_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram1_run0 0 0 3 10 (-62094493497427) false).map Grid.toRows)
private def box27789_0_gram1_left : Option (Grid 12) := box27789_0_gram1_leftRows.map Grid.ofRows
private theorem box27789_0_gram1_left_eq : splitChild? row27789Orientation.signs box27789_0_gram1_run0 0 0 3 10 (-62094493497427) false = box27789_0_gram1_left := by decide +kernel

private def box27789_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram1_run0 0 0 3 10 (-62094493497427) true).map Grid.toRows)
private def box27789_0_gram1_right : Option (Grid 12) := box27789_0_gram1_rightRows.map Grid.ofRows
private theorem box27789_0_gram1_right_eq : splitChild? row27789Orientation.signs box27789_0_gram1_run0 0 0 3 10 (-62094493497427) true = box27789_0_gram1_right := by decide +kernel

private def box27789_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram1_left.bind (run row27789Orientation.signs 11 0x7620607270626094765364a965a3a68373a5a693a093))).map Grid.toRows)
private def box27789_0_gram2_run0 : Option (Grid 12) := box27789_0_gram2_run0Rows.map Grid.ofRows
private theorem box27789_0_gram2_run0_eq : (box27789_0_gram1_left.bind (run row27789Orientation.signs 11 0x7620607270626094765364a965a3a68373a5a693a093)) = box27789_0_gram2_run0 := by decide +kernel

private theorem box27789_0_gram2_run : box27789_0_gram1_left.bind (run row27789Orientation.signs 11 0x7620607270626094765364a965a3a68373a5a693a093) = box27789_0_gram2_run0 :=
  box27789_0_gram2_run0_eq

private def box27789_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram2_run0 0 0 1 10 (84369692726793) false).map Grid.toRows)
private def box27789_0_gram2_left : Option (Grid 12) := box27789_0_gram2_leftRows.map Grid.ofRows
private theorem box27789_0_gram2_left_eq : splitChild? row27789Orientation.signs box27789_0_gram2_run0 0 0 1 10 (84369692726793) false = box27789_0_gram2_left := by decide +kernel

private def box27789_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram2_run0 0 0 1 10 (84369692726793) true).map Grid.toRows)
private def box27789_0_gram2_right : Option (Grid 12) := box27789_0_gram2_rightRows.map Grid.ofRows
private theorem box27789_0_gram2_right_eq : splitChild? row27789Orientation.signs box27789_0_gram2_run0 0 0 1 10 (84369692726793) true = box27789_0_gram2_right := by decide +kernel

private def box27789_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram2_left.bind (run row27789Orientation.signs 9 0x6497648797b6b796b7847684b75487a154a1))).map Grid.toRows)
private def box27789_0_gram3_run0 : Option (Grid 12) := box27789_0_gram3_run0Rows.map Grid.ofRows
private theorem box27789_0_gram3_run0_eq : (box27789_0_gram2_left.bind (run row27789Orientation.signs 9 0x6497648797b6b796b7847684b75487a154a1)) = box27789_0_gram3_run0 := by decide +kernel

private theorem box27789_0_gram3_run : box27789_0_gram2_left.bind (run row27789Orientation.signs 9 0x6497648797b6b796b7847684b75487a154a1) = box27789_0_gram3_run0 :=
  box27789_0_gram3_run0_eq

def box27789_0_gram3 : Tree 12 := .close 9 0x6497648797b6b796b7847684b75487a154a1
private theorem box27789_0_gram3_checked : box27789_0_gram3.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27789_0_gram3_run (by decide +kernel)

private def box27789_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram2_right.bind (run row27789Orientation.signs 19 0x9761764197316490648061807620731073a88063876171a46194709491a361a380a397a1a031))).map Grid.toRows)
private def box27789_0_gram4_run0 : Option (Grid 12) := box27789_0_gram4_run0Rows.map Grid.ofRows
private theorem box27789_0_gram4_run0_eq : (box27789_0_gram2_right.bind (run row27789Orientation.signs 19 0x9761764197316490648061807620731073a88063876171a46194709491a361a380a397a1a031)) = box27789_0_gram4_run0 := by decide +kernel

private theorem box27789_0_gram4_run : box27789_0_gram2_right.bind (run row27789Orientation.signs 19 0x9761764197316490648061807620731073a88063876171a46194709491a361a380a397a1a031) = box27789_0_gram4_run0 :=
  box27789_0_gram4_run0_eq

def box27789_0_gram4 : Tree 12 := .close 19 0x9761764197316490648061807620731073a88063876171a46194709491a361a380a397a1a031
private theorem box27789_0_gram4_checked : box27789_0_gram4.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27789_0_gram4_run (by decide +kernel)

def box27789_0_gram2 : Tree 12 := .split 11 0x7620607270626094765364a965a3a68373a5a693a093 1 10 (84369692726793) box27789_0_gram3 box27789_0_gram4
private theorem box27789_0_gram2_checked : box27789_0_gram2.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27789_0_gram2_run box27789_0_gram2_left_eq box27789_0_gram2_right_eq box27789_0_gram3_checked box27789_0_gram4_checked

private def box27789_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram1_right.bind (run row27789Orientation.signs 9 0x608380a3a031a091a072709497a191a3a693))).map Grid.toRows)
private def box27789_0_gram5_run0 : Option (Grid 12) := box27789_0_gram5_run0Rows.map Grid.ofRows
private theorem box27789_0_gram5_run0_eq : (box27789_0_gram1_right.bind (run row27789Orientation.signs 9 0x608380a3a031a091a072709497a191a3a693)) = box27789_0_gram5_run0 := by decide +kernel

private theorem box27789_0_gram5_run : box27789_0_gram1_right.bind (run row27789Orientation.signs 9 0x608380a3a031a091a072709497a191a3a693) = box27789_0_gram5_run0 :=
  box27789_0_gram5_run0_eq

private def box27789_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram5_run0 0 0 1 10 (84369692726793) false).map Grid.toRows)
private def box27789_0_gram5_left : Option (Grid 12) := box27789_0_gram5_leftRows.map Grid.ofRows
private theorem box27789_0_gram5_left_eq : splitChild? row27789Orientation.signs box27789_0_gram5_run0 0 0 1 10 (84369692726793) false = box27789_0_gram5_left := by decide +kernel

private def box27789_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram5_run0 0 0 1 10 (84369692726793) true).map Grid.toRows)
private def box27789_0_gram5_right : Option (Grid 12) := box27789_0_gram5_rightRows.map Grid.ofRows
private theorem box27789_0_gram5_right_eq : splitChild? row27789Orientation.signs box27789_0_gram5_run0 0 0 1 10 (84369692726793) true = box27789_0_gram5_right := by decide +kernel

private def box27789_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram5_left.bind (run row27789Orientation.signs 13 0x706276817031732061a973a891a471a4a194709491a397a187a1))).map Grid.toRows)
private def box27789_0_gram6_run0 : Option (Grid 12) := box27789_0_gram6_run0Rows.map Grid.ofRows
private theorem box27789_0_gram6_run0_eq : (box27789_0_gram5_left.bind (run row27789Orientation.signs 13 0x706276817031732061a973a891a471a4a194709491a397a187a1)) = box27789_0_gram6_run0 := by decide +kernel

private theorem box27789_0_gram6_run : box27789_0_gram5_left.bind (run row27789Orientation.signs 13 0x706276817031732061a973a891a471a4a194709491a397a187a1) = box27789_0_gram6_run0 :=
  box27789_0_gram6_run0_eq

def box27789_0_gram6 : Tree 12 := .close 13 0x706276817031732061a973a891a471a4a194709491a397a187a1
private theorem box27789_0_gram6_checked : box27789_0_gram6.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box27789_0_gram6_run (by decide +kernel)

private def box27789_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram5_right.bind (run row27789Orientation.signs 2 0x732071a4))).map Grid.toRows)
private def box27789_0_gram7_run0 : Option (Grid 12) := box27789_0_gram7_run0Rows.map Grid.ofRows
private theorem box27789_0_gram7_run0_eq : (box27789_0_gram5_right.bind (run row27789Orientation.signs 2 0x732071a4)) = box27789_0_gram7_run0 := by decide +kernel

private theorem box27789_0_gram7_run : box27789_0_gram5_right.bind (run row27789Orientation.signs 2 0x732071a4) = box27789_0_gram7_run0 :=
  box27789_0_gram7_run0_eq

private def box27789_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram7_run0 0 0 3 10 (-37852185785669) false).map Grid.toRows)
private def box27789_0_gram7_left : Option (Grid 12) := box27789_0_gram7_leftRows.map Grid.ofRows
private theorem box27789_0_gram7_left_eq : splitChild? row27789Orientation.signs box27789_0_gram7_run0 0 0 3 10 (-37852185785669) false = box27789_0_gram7_left := by decide +kernel

private def box27789_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram7_run0 0 0 3 10 (-37852185785669) true).map Grid.toRows)
private def box27789_0_gram7_right : Option (Grid 12) := box27789_0_gram7_rightRows.map Grid.ofRows
private theorem box27789_0_gram7_right_eq : splitChild? row27789Orientation.signs box27789_0_gram7_run0 0 0 3 10 (-37852185785669) true = box27789_0_gram7_right := by decide +kernel

private def box27789_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031))).map Grid.toRows)
private def box27789_0_gram8_run0 : Option (Grid 12) := box27789_0_gram8_run0Rows.map Grid.ofRows
private theorem box27789_0_gram8_run0_eq : (box27789_0_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031)) = box27789_0_gram8_run0 := by decide +kernel

private theorem box27789_0_gram8_run : box27789_0_gram7_left.bind (run row27789Orientation.signs 3 0x608380a3a031) = box27789_0_gram8_run0 :=
  box27789_0_gram8_run0_eq

private def box27789_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram8_run0 0 0 1 10 (104334297113235) false).map Grid.toRows)
private def box27789_0_gram8_left : Option (Grid 12) := box27789_0_gram8_leftRows.map Grid.ofRows
private theorem box27789_0_gram8_left_eq : splitChild? row27789Orientation.signs box27789_0_gram8_run0 0 0 1 10 (104334297113235) false = box27789_0_gram8_left := by decide +kernel

private def box27789_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram8_run0 0 0 1 10 (104334297113235) true).map Grid.toRows)
private def box27789_0_gram8_right : Option (Grid 12) := box27789_0_gram8_rightRows.map Grid.ofRows
private theorem box27789_0_gram8_right_eq : splitChild? row27789Orientation.signs box27789_0_gram8_run0 0 0 1 10 (104334297113235) true = box27789_0_gram8_right := by decide +kernel

private def box27789_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram8_left.bind (run row27789Orientation.signs 8 0x70627681703173a071a487a173a1a031))).map Grid.toRows)
private def box27789_0_gram9_run0 : Option (Grid 12) := box27789_0_gram9_run0Rows.map Grid.ofRows
private theorem box27789_0_gram9_run0_eq : (box27789_0_gram8_left.bind (run row27789Orientation.signs 8 0x70627681703173a071a487a173a1a031)) = box27789_0_gram9_run0 := by decide +kernel

private theorem box27789_0_gram9_run : box27789_0_gram8_left.bind (run row27789Orientation.signs 8 0x70627681703173a071a487a173a1a031) = box27789_0_gram9_run0 :=
  box27789_0_gram9_run0_eq

def box27789_0_gram9 : Tree 12 := .close 8 0x70627681703173a071a487a173a1a031
private theorem box27789_0_gram9_checked : box27789_0_gram9.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27789_0_gram9_run (by decide +kernel)

private def box27789_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram8_right.bind (run row27789Orientation.signs 6 0x8074806360727062768187a1))).map Grid.toRows)
private def box27789_0_gram10_run0 : Option (Grid 12) := box27789_0_gram10_run0Rows.map Grid.ofRows
private theorem box27789_0_gram10_run0_eq : (box27789_0_gram8_right.bind (run row27789Orientation.signs 6 0x8074806360727062768187a1)) = box27789_0_gram10_run0 := by decide +kernel

private theorem box27789_0_gram10_run : box27789_0_gram8_right.bind (run row27789Orientation.signs 6 0x8074806360727062768187a1) = box27789_0_gram10_run0 :=
  box27789_0_gram10_run0_eq

def box27789_0_gram10 : Tree 12 := .close 6 0x8074806360727062768187a1
private theorem box27789_0_gram10_checked : box27789_0_gram10.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27789_0_gram10_run (by decide +kernel)

def box27789_0_gram8 : Tree 12 := .split 3 0x608380a3a031 1 10 (104334297113235) box27789_0_gram9 box27789_0_gram10
private theorem box27789_0_gram8_checked : box27789_0_gram8.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box27789_0_gram8_run box27789_0_gram8_left_eq box27789_0_gram8_right_eq box27789_0_gram9_checked box27789_0_gram10_checked

private def box27789_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram7_right.bind (run row27789Orientation.signs 19 0x762076536072706273a153717320739470946083765397a143a173914391974191a380a3a031))).map Grid.toRows)
private def box27789_0_gram11_run0 : Option (Grid 12) := box27789_0_gram11_run0Rows.map Grid.ofRows
private theorem box27789_0_gram11_run0_eq : (box27789_0_gram7_right.bind (run row27789Orientation.signs 19 0x762076536072706273a153717320739470946083765397a143a173914391974191a380a3a031)) = box27789_0_gram11_run0 := by decide +kernel

private theorem box27789_0_gram11_run : box27789_0_gram7_right.bind (run row27789Orientation.signs 19 0x762076536072706273a153717320739470946083765397a143a173914391974191a380a3a031) = box27789_0_gram11_run0 :=
  box27789_0_gram11_run0_eq

def box27789_0_gram11 : Tree 12 := .close 19 0x762076536072706273a153717320739470946083765397a143a173914391974191a380a3a031
private theorem box27789_0_gram11_checked : box27789_0_gram11.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box27789_0_gram11_run (by decide +kernel)

def box27789_0_gram7 : Tree 12 := .split 2 0x732071a4 3 10 (-37852185785669) box27789_0_gram8 box27789_0_gram11
private theorem box27789_0_gram7_checked : box27789_0_gram7.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27789_0_gram7_run box27789_0_gram7_left_eq box27789_0_gram7_right_eq box27789_0_gram8_checked box27789_0_gram11_checked

def box27789_0_gram5 : Tree 12 := .split 9 0x608380a3a031a091a072709497a191a3a693 1 10 (84369692726793) box27789_0_gram6 box27789_0_gram7
private theorem box27789_0_gram5_checked : box27789_0_gram5.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27789_0_gram5_run box27789_0_gram5_left_eq box27789_0_gram5_right_eq box27789_0_gram6_checked box27789_0_gram7_checked

def box27789_0_gram1 : Tree 12 := .split 5 0x7395709497a191a591a4 3 10 (-62094493497427) box27789_0_gram2 box27789_0_gram5
private theorem box27789_0_gram1_checked : box27789_0_gram1.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27789_0_gram1_run box27789_0_gram1_left_eq box27789_0_gram1_right_eq box27789_0_gram2_checked box27789_0_gram5_checked

private def box27789_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81))).map Grid.toRows)
private def box27789_0_gram12_run0 : Option (Grid 12) := box27789_0_gram12_run0Rows.map Grid.ofRows
private theorem box27789_0_gram12_run0_eq : (box27789_0_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81)) = box27789_0_gram12_run0 := by decide +kernel

private theorem box27789_0_gram12_run : box27789_0_gram0_right.bind (run row27789Orientation.signs 2 0xb1a5ba81) = box27789_0_gram12_run0 :=
  box27789_0_gram12_run0_eq

private def box27789_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram12_run0 0 0 3 10 (-62094493497427) false).map Grid.toRows)
private def box27789_0_gram12_left : Option (Grid 12) := box27789_0_gram12_leftRows.map Grid.ofRows
private theorem box27789_0_gram12_left_eq : splitChild? row27789Orientation.signs box27789_0_gram12_run0 0 0 3 10 (-62094493497427) false = box27789_0_gram12_left := by decide +kernel

private def box27789_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram12_run0 0 0 3 10 (-62094493497427) true).map Grid.toRows)
private def box27789_0_gram12_right : Option (Grid 12) := box27789_0_gram12_rightRows.map Grid.ofRows
private theorem box27789_0_gram12_right_eq : splitChild? row27789Orientation.signs box27789_0_gram12_run0 0 0 3 10 (-62094493497427) true = box27789_0_gram12_right := by decide +kernel

private def box27789_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram12_left.bind (run row27789Orientation.signs 32 0xa764a690649076206094607270627681648161806094618480636072768170a4619464b361a380a3a683a03163b943b9b3a943b8b3a871a491a3a693a093a653a153))).map Grid.toRows)
private def box27789_0_gram13_run0 : Option (Grid 12) := box27789_0_gram13_run0Rows.map Grid.ofRows
private theorem box27789_0_gram13_run0_eq : (box27789_0_gram12_left.bind (run row27789Orientation.signs 32 0xa764a690649076206094607270627681648161806094618480636072768170a4619464b361a380a3a683a03163b943b9b3a943b8b3a871a491a3a693a093a653a153)) = box27789_0_gram13_run0 := by decide +kernel

private def box27789_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram13_run0.bind (run row27789Orientation.signs 1 0xa764))).map Grid.toRows)
private def box27789_0_gram13_run32 : Option (Grid 12) := box27789_0_gram13_run32Rows.map Grid.ofRows
private theorem box27789_0_gram13_run32_eq : (box27789_0_gram13_run0.bind (run row27789Orientation.signs 1 0xa764)) = box27789_0_gram13_run32 := by decide +kernel

private theorem box27789_0_gram13_run : box27789_0_gram12_left.bind (run row27789Orientation.signs 33 0xa764a690649076206094607270627681648161806094618480636072768170a4619464b361a380a3a683a03163b943b9b3a943b8b3a871a491a3a693a093a653a153) = box27789_0_gram13_run32 :=
  run_from_eq row27789Orientation.signs 32 1 0xa764a690649076206094607270627681648161806094618480636072768170a4619464b361a380a3a683a03163b943b9b3a943b8b3a871a491a3a693a093a653a153 box27789_0_gram13_run0_eq (box27789_0_gram13_run32_eq)

def box27789_0_gram13 : Tree 12 := .close 33 0xa764a690649076206094607270627681648161806094618480636072768170a4619464b361a380a3a683a03163b943b9b3a943b8b3a871a491a3a693a093a653a153
private theorem box27789_0_gram13_checked : box27789_0_gram13.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27789_0_gram13_run (by decide +kernel)

private theorem box27789_0_gram14_run : box27789_0_gram12_right.bind (run row27789Orientation.signs 0 0x0) = box27789_0_gram12_right :=
  run_from_zero row27789Orientation.signs 0 box27789_0_gram12_right

private def box27789_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram12_right 0 0 1 10 (164228110272561) false).map Grid.toRows)
private def box27789_0_gram14_left : Option (Grid 12) := box27789_0_gram14_leftRows.map Grid.ofRows
private theorem box27789_0_gram14_left_eq : splitChild? row27789Orientation.signs box27789_0_gram12_right 0 0 1 10 (164228110272561) false = box27789_0_gram14_left := by decide +kernel

private def box27789_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram12_right 0 0 1 10 (164228110272561) true).map Grid.toRows)
private def box27789_0_gram14_right : Option (Grid 12) := box27789_0_gram14_rightRows.map Grid.ofRows
private theorem box27789_0_gram14_right_eq : splitChild? row27789Orientation.signs box27789_0_gram12_right 0 0 1 10 (164228110272561) true = box27789_0_gram14_right := by decide +kernel

private def box27789_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram14_left.bind (run row27789Orientation.signs 18 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba41b7415041b1a591a571a454a1))).map Grid.toRows)
private def box27789_0_gram15_run0 : Option (Grid 12) := box27789_0_gram15_run0Rows.map Grid.ofRows
private theorem box27789_0_gram15_run0_eq : (box27789_0_gram14_left.bind (run row27789Orientation.signs 18 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba41b7415041b1a591a571a454a1)) = box27789_0_gram15_run0 := by decide +kernel

private theorem box27789_0_gram15_run : box27789_0_gram14_left.bind (run row27789Orientation.signs 18 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba41b7415041b1a591a571a454a1) = box27789_0_gram15_run0 :=
  box27789_0_gram15_run0_eq

private def box27789_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram15_run0 0 0 3 10 (-37852185785669) false).map Grid.toRows)
private def box27789_0_gram15_left : Option (Grid 12) := box27789_0_gram15_leftRows.map Grid.ofRows
private theorem box27789_0_gram15_left_eq : splitChild? row27789Orientation.signs box27789_0_gram15_run0 0 0 3 10 (-37852185785669) false = box27789_0_gram15_left := by decide +kernel

private def box27789_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram15_run0 0 0 3 10 (-37852185785669) true).map Grid.toRows)
private def box27789_0_gram15_right : Option (Grid 12) := box27789_0_gram15_rightRows.map Grid.ofRows
private theorem box27789_0_gram15_right_eq : splitChild? row27789Orientation.signs box27789_0_gram15_run0 0 0 3 10 (-37852185785669) true = box27789_0_gram15_right := by decide +kernel

private def box27789_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram15_left.bind (run row27789Orientation.signs 21 0x706276b1b781b7517051b1a56194609464b343b150b1ba41b03143b9b3a8b3a5b1a5b08480a3ba41a031))).map Grid.toRows)
private def box27789_0_gram16_run0 : Option (Grid 12) := box27789_0_gram16_run0Rows.map Grid.ofRows
private theorem box27789_0_gram16_run0_eq : (box27789_0_gram15_left.bind (run row27789Orientation.signs 21 0x706276b1b781b7517051b1a56194609464b343b150b1ba41b03143b9b3a8b3a5b1a5b08480a3ba41a031)) = box27789_0_gram16_run0 := by decide +kernel

private theorem box27789_0_gram16_run : box27789_0_gram15_left.bind (run row27789Orientation.signs 21 0x706276b1b781b7517051b1a56194609464b343b150b1ba41b03143b9b3a8b3a5b1a5b08480a3ba41a031) = box27789_0_gram16_run0 :=
  box27789_0_gram16_run0_eq

def box27789_0_gram16 : Tree 12 := .close 21 0x706276b1b781b7517051b1a56194609464b343b150b1ba41b03143b9b3a8b3a5b1a5b08480a3ba41a031
private theorem box27789_0_gram16_checked : box27789_0_gram16.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box27789_0_gram16_run (by decide +kernel)

private def box27789_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram15_right.bind (run row27789Orientation.signs 16 0xb1a5ba41a6b9b1a5ba41b1a5ba51ba41b1a5ba41b1a5ba4143a5b1a5a693ba41))).map Grid.toRows)
private def box27789_0_gram17_run0 : Option (Grid 12) := box27789_0_gram17_run0Rows.map Grid.ofRows
private theorem box27789_0_gram17_run0_eq : (box27789_0_gram15_right.bind (run row27789Orientation.signs 16 0xb1a5ba41a6b9b1a5ba41b1a5ba51ba41b1a5ba41b1a5ba4143a5b1a5a693ba41)) = box27789_0_gram17_run0 := by decide +kernel

private theorem box27789_0_gram17_run : box27789_0_gram15_right.bind (run row27789Orientation.signs 16 0xb1a5ba41a6b9b1a5ba41b1a5ba51ba41b1a5ba41b1a5ba4143a5b1a5a693ba41) = box27789_0_gram17_run0 :=
  box27789_0_gram17_run0_eq

private def box27789_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram17_run0 0 0 1 10 (144263505886119) false).map Grid.toRows)
private def box27789_0_gram17_left : Option (Grid 12) := box27789_0_gram17_leftRows.map Grid.ofRows
private theorem box27789_0_gram17_left_eq : splitChild? row27789Orientation.signs box27789_0_gram17_run0 0 0 1 10 (144263505886119) false = box27789_0_gram17_left := by decide +kernel

private def box27789_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27789Orientation.signs box27789_0_gram17_run0 0 0 1 10 (144263505886119) true).map Grid.toRows)
private def box27789_0_gram17_right : Option (Grid 12) := box27789_0_gram17_rightRows.map Grid.ofRows
private theorem box27789_0_gram17_right_eq : splitChild? row27789Orientation.signs box27789_0_gram17_run0 0 0 1 10 (144263505886119) true = box27789_0_gram17_right := by decide +kernel

private def box27789_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram17_left.bind (run row27789Orientation.signs 27 0x608380636072706276b1b7a1b78170515041403163b961b9b3a8b3a5b1a575a471a4619491a380a360a350a354a153a143a1ba41a031))).map Grid.toRows)
private def box27789_0_gram18_run0 : Option (Grid 12) := box27789_0_gram18_run0Rows.map Grid.ofRows
private theorem box27789_0_gram18_run0_eq : (box27789_0_gram17_left.bind (run row27789Orientation.signs 27 0x608380636072706276b1b7a1b78170515041403163b961b9b3a8b3a5b1a575a471a4619491a380a360a350a354a153a143a1ba41a031)) = box27789_0_gram18_run0 := by decide +kernel

private theorem box27789_0_gram18_run : box27789_0_gram17_left.bind (run row27789Orientation.signs 27 0x608380636072706276b1b7a1b78170515041403163b961b9b3a8b3a5b1a575a471a4619491a380a360a350a354a153a143a1ba41a031) = box27789_0_gram18_run0 :=
  box27789_0_gram18_run0_eq

def box27789_0_gram18 : Tree 12 := .close 27 0x608380636072706276b1b7a1b78170515041403163b961b9b3a8b3a5b1a575a471a4619491a380a360a350a354a153a143a1ba41a031
private theorem box27789_0_gram18_checked : box27789_0_gram18.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27789_0_gram18_run (by decide +kernel)

private def box27789_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram17_right.bind (run row27789Orientation.signs 25 0xb096b0a550a46084a0638063607276b1b7a1ba517051ba41b031a6b963b961b950a9b3a8b3a5b1a591a571a4ba51ba41a031))).map Grid.toRows)
private def box27789_0_gram19_run0 : Option (Grid 12) := box27789_0_gram19_run0Rows.map Grid.ofRows
private theorem box27789_0_gram19_run0_eq : (box27789_0_gram17_right.bind (run row27789Orientation.signs 25 0xb096b0a550a46084a0638063607276b1b7a1ba517051ba41b031a6b963b961b950a9b3a8b3a5b1a591a571a4ba51ba41a031)) = box27789_0_gram19_run0 := by decide +kernel

private theorem box27789_0_gram19_run : box27789_0_gram17_right.bind (run row27789Orientation.signs 25 0xb096b0a550a46084a0638063607276b1b7a1ba517051ba41b031a6b963b961b950a9b3a8b3a5b1a591a571a4ba51ba41a031) = box27789_0_gram19_run0 :=
  box27789_0_gram19_run0_eq

def box27789_0_gram19 : Tree 12 := .close 25 0xb096b0a550a46084a0638063607276b1b7a1ba517051ba41b031a6b963b961b950a9b3a8b3a5b1a591a571a4ba51ba41a031
private theorem box27789_0_gram19_checked : box27789_0_gram19.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27789_0_gram19_run (by decide +kernel)

def box27789_0_gram17 : Tree 12 := .split 16 0xb1a5ba41a6b9b1a5ba41b1a5ba51ba41b1a5ba41b1a5ba4143a5b1a5a693ba41 1 10 (144263505886119) box27789_0_gram18 box27789_0_gram19
private theorem box27789_0_gram17_checked : box27789_0_gram17.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box27789_0_gram17_run box27789_0_gram17_left_eq box27789_0_gram17_right_eq box27789_0_gram18_checked box27789_0_gram19_checked

def box27789_0_gram15 : Tree 12 := .split 18 0xb1a5ba41b1a5ba41b1a5ba41b1a5ba41b1a55471a051ba41b7415041b1a591a571a454a1 3 10 (-37852185785669) box27789_0_gram16 box27789_0_gram17
private theorem box27789_0_gram15_checked : box27789_0_gram15.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box27789_0_gram15_run box27789_0_gram15_left_eq box27789_0_gram15_right_eq box27789_0_gram16_checked box27789_0_gram17_checked

private def box27789_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram14_right.bind (run row27789Orientation.signs 32 0xb120b21021b7b096b1a571a4b08460848063607276b1ba517051ba41b741b03161b950a9a1b8b7a8b1a591a571a480a387a1ba51a051a03150a9a1b5b3a5b1a5ba81ba51a031))).map Grid.toRows)
private def box27789_0_gram20_run0 : Option (Grid 12) := box27789_0_gram20_run0Rows.map Grid.ofRows
private theorem box27789_0_gram20_run0_eq : (box27789_0_gram14_right.bind (run row27789Orientation.signs 32 0xb120b21021b7b096b1a571a4b08460848063607276b1ba517051ba41b741b03161b950a9a1b8b7a8b1a591a571a480a387a1ba51a051a03150a9a1b5b3a5b1a5ba81ba51a031)) = box27789_0_gram20_run0 := by decide +kernel

private def box27789_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27789_0_gram20_run0.bind (run row27789Orientation.signs 3 0xb120b21021b7))).map Grid.toRows)
private def box27789_0_gram20_run32 : Option (Grid 12) := box27789_0_gram20_run32Rows.map Grid.ofRows
private theorem box27789_0_gram20_run32_eq : (box27789_0_gram20_run0.bind (run row27789Orientation.signs 3 0xb120b21021b7)) = box27789_0_gram20_run32 := by decide +kernel

private theorem box27789_0_gram20_run : box27789_0_gram14_right.bind (run row27789Orientation.signs 35 0xb120b21021b7b096b1a571a4b08460848063607276b1ba517051ba41b741b03161b950a9a1b8b7a8b1a591a571a480a387a1ba51a051a03150a9a1b5b3a5b1a5ba81ba51a031) = box27789_0_gram20_run32 :=
  run_from_eq row27789Orientation.signs 32 3 0xb120b21021b7b096b1a571a4b08460848063607276b1ba517051ba41b741b03161b950a9a1b8b7a8b1a591a571a480a387a1ba51a051a03150a9a1b5b3a5b1a5ba81ba51a031 box27789_0_gram20_run0_eq (box27789_0_gram20_run32_eq)

def box27789_0_gram20 : Tree 12 := .close 35 0xb120b21021b7b096b1a571a4b08460848063607276b1ba517051ba41b741b03161b950a9a1b8b7a8b1a591a571a480a387a1ba51a051a03150a9a1b5b3a5b1a5ba81ba51a031
private theorem box27789_0_gram20_checked : box27789_0_gram20.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27789_0_gram20_run (by decide +kernel)

def box27789_0_gram14 : Tree 12 := .split 0 0x0 1 10 (164228110272561) box27789_0_gram15 box27789_0_gram20
private theorem box27789_0_gram14_checked : box27789_0_gram14.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box27789_0_gram14_run box27789_0_gram14_left_eq box27789_0_gram14_right_eq box27789_0_gram15_checked box27789_0_gram20_checked

def box27789_0_gram12 : Tree 12 := .split 2 0xb1a5ba81 3 10 (-62094493497427) box27789_0_gram13 box27789_0_gram14
private theorem box27789_0_gram12_checked : box27789_0_gram12.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27789_0_gram12_run box27789_0_gram12_left_eq box27789_0_gram12_right_eq box27789_0_gram13_checked box27789_0_gram14_checked

def box27789_0_gram0 : Tree 12 := .split 12 0xb29692b6b29692b6b29661b892b6a395a1756184a093b041 1 10 (124298901499677) box27789_0_gram1 box27789_0_gram12
private theorem box27789_0_gram0_checked : box27789_0_gram0.checkToFrom row27789Orientation.signs (fun _ => false) box27789_0_start = true :=
  Tree.checkToFrom_split_eq box27789_0_gram0_run box27789_0_gram0_left_eq box27789_0_gram0_right_eq box27789_0_gram1_checked box27789_0_gram12_checked

def box27789_0 : CoherenceTree 12 := .box box27789_0_gram0

theorem box27789_0_checked : box27789_0.withAngles row27789Pattern row27789Orientation.signs row27789Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27789Pattern) (s := row27789Orientation.signs) (cuts := row27789Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27789_0_gram0)
    box27789_0_start_eq box27789_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
