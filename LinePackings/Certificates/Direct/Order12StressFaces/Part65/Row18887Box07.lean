module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18887_7_start : Option (Grid 12) := box18887_7_startRows.map Grid.ofRows
private theorem box18887_7_start_eq : (some (angleStart row18887Pattern row18887Cuts (206373934487043, 206743370393976))) = box18887_7_start := by decide +kernel

private def box18887_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_start.bind (run row18887Orientation.signs 26 0xa374a174215375a174a154a143512130321064a575a491a4a174215374a121303210a174215342512130321074a961a7b08354a1))).map Grid.toRows)
private def box18887_7_gram0_run0 : Option (Grid 12) := box18887_7_gram0_run0Rows.map Grid.ofRows
private theorem box18887_7_gram0_run0_eq : (box18887_7_start.bind (run row18887Orientation.signs 26 0xa374a174215375a174a154a143512130321064a575a491a4a174215374a121303210a174215342512130321074a961a7b08354a1)) = box18887_7_gram0_run0 := by decide +kernel

private theorem box18887_7_gram0_run : box18887_7_start.bind (run row18887Orientation.signs 26 0xa374a174215375a174a154a143512130321064a575a491a4a174215374a121303210a174215342512130321074a961a7b08354a1) = box18887_7_gram0_run0 :=
  box18887_7_gram0_run0_eq

private def box18887_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_7_gram0_run0 0 0 3 10 (-125792703065399) false).map Grid.toRows)
private def box18887_7_gram0_left : Option (Grid 12) := box18887_7_gram0_leftRows.map Grid.ofRows
private theorem box18887_7_gram0_left_eq : splitChild? row18887Orientation.signs box18887_7_gram0_run0 0 0 3 10 (-125792703065399) false = box18887_7_gram0_left := by decide +kernel

private def box18887_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_7_gram0_run0 0 0 3 10 (-125792703065399) true).map Grid.toRows)
private def box18887_7_gram0_right : Option (Grid 12) := box18887_7_gram0_rightRows.map Grid.ofRows
private theorem box18887_7_gram0_right_eq : splitChild? row18887Orientation.signs box18887_7_gram0_run0 0 0 3 10 (-125792703065399) true = box18887_7_gram0_right := by decide +kernel

private def box18887_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram0_left.bind (run row18887Orientation.signs 19 0x502121306120321021536052502121303210215321303210215321303210215343a121303210))).map Grid.toRows)
private def box18887_7_gram1_run0 : Option (Grid 12) := box18887_7_gram1_run0Rows.map Grid.ofRows
private theorem box18887_7_gram1_run0_eq : (box18887_7_gram0_left.bind (run row18887Orientation.signs 19 0x502121306120321021536052502121303210215321303210215321303210215343a121303210)) = box18887_7_gram1_run0 := by decide +kernel

private theorem box18887_7_gram1_run : box18887_7_gram0_left.bind (run row18887Orientation.signs 19 0x502121306120321021536052502121303210215321303210215321303210215343a121303210) = box18887_7_gram1_run0 :=
  box18887_7_gram1_run0_eq

private def box18887_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_7_gram1_run0 0 0 3 10 (-166268036729688) false).map Grid.toRows)
private def box18887_7_gram1_left : Option (Grid 12) := box18887_7_gram1_leftRows.map Grid.ofRows
private theorem box18887_7_gram1_left_eq : splitChild? row18887Orientation.signs box18887_7_gram1_run0 0 0 3 10 (-166268036729688) false = box18887_7_gram1_left := by decide +kernel

private def box18887_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_7_gram1_run0 0 0 3 10 (-166268036729688) true).map Grid.toRows)
private def box18887_7_gram1_right : Option (Grid 12) := box18887_7_gram1_rightRows.map Grid.ofRows
private theorem box18887_7_gram1_right_eq : splitChild? row18887Orientation.signs box18887_7_gram1_run0 0 0 3 10 (-166268036729688) true = box18887_7_gram1_right := by decide +kernel

private def box18887_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram1_left.bind (run row18887Orientation.signs 23 0x6431613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1))).map Grid.toRows)
private def box18887_7_gram2_run0 : Option (Grid 12) := box18887_7_gram2_run0Rows.map Grid.ofRows
private theorem box18887_7_gram2_run0_eq : (box18887_7_gram1_left.bind (run row18887Orientation.signs 23 0x6431613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1)) = box18887_7_gram2_run0 := by decide +kernel

private theorem box18887_7_gram2_run : box18887_7_gram1_left.bind (run row18887Orientation.signs 23 0x6431613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1) = box18887_7_gram2_run0 :=
  box18887_7_gram2_run0_eq

def box18887_7_gram2 : Tree 12 := .close 23 0x6431613064b863a864756352605275a174a154a186716120658764a575a487a381a3b4935483a173603263a143a1
private theorem box18887_7_gram2_checked : box18887_7_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box18887_7_gram2_run (by decide +kernel)

private def box18887_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram1_right.bind (run row18887Orientation.signs 7 0x423164b863a886b743a7b48787a3))).map Grid.toRows)
private def box18887_7_gram3_run0 : Option (Grid 12) := box18887_7_gram3_run0Rows.map Grid.ofRows
private theorem box18887_7_gram3_run0_eq : (box18887_7_gram1_right.bind (run row18887Orientation.signs 7 0x423164b863a886b743a7b48787a3)) = box18887_7_gram3_run0 := by decide +kernel

private theorem box18887_7_gram3_run : box18887_7_gram1_right.bind (run row18887Orientation.signs 7 0x423164b863a886b743a7b48787a3) = box18887_7_gram3_run0 :=
  box18887_7_gram3_run0_eq

private def box18887_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_7_gram3_run0 0 0 1 10 (57801714977534) false).map Grid.toRows)
private def box18887_7_gram3_left : Option (Grid 12) := box18887_7_gram3_leftRows.map Grid.ofRows
private theorem box18887_7_gram3_left_eq : splitChild? row18887Orientation.signs box18887_7_gram3_run0 0 0 1 10 (57801714977534) false = box18887_7_gram3_left := by decide +kernel

private def box18887_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_7_gram3_run0 0 0 1 10 (57801714977534) true).map Grid.toRows)
private def box18887_7_gram3_right : Option (Grid 12) := box18887_7_gram3_rightRows.map Grid.ofRows
private theorem box18887_7_gram3_right_eq : splitChild? row18887Orientation.signs box18887_7_gram3_run0 0 0 1 10 (57801714977534) true = box18887_7_gram3_right := by decide +kernel

private def box18887_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram3_left.bind (run row18887Orientation.signs 26 0xb320b385b084b263b4536352b53263a1b231b130b5206120b084b263b063605263a865878675b1946574917475a174a154a163a1))).map Grid.toRows)
private def box18887_7_gram4_run0 : Option (Grid 12) := box18887_7_gram4_run0Rows.map Grid.ofRows
private theorem box18887_7_gram4_run0_eq : (box18887_7_gram3_left.bind (run row18887Orientation.signs 26 0xb320b385b084b263b4536352b53263a1b231b130b5206120b084b263b063605263a865878675b1946574917475a174a154a163a1)) = box18887_7_gram4_run0 := by decide +kernel

private theorem box18887_7_gram4_run : box18887_7_gram3_left.bind (run row18887Orientation.signs 26 0xb320b385b084b263b4536352b53263a1b231b130b5206120b084b263b063605263a865878675b1946574917475a174a154a163a1) = box18887_7_gram4_run0 :=
  box18887_7_gram4_run0_eq

def box18887_7_gram4 : Tree 12 := .close 26 0xb320b385b084b263b4536352b53263a1b231b130b5206120b084b263b063605263a865878675b1946574917475a174a154a163a1
private theorem box18887_7_gram4_checked : box18887_7_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box18887_7_gram4_run (by decide +kernel)

private def box18887_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram3_right.bind (run row18887Orientation.signs 19 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471))).map Grid.toRows)
private def box18887_7_gram5_run0 : Option (Grid 12) := box18887_7_gram5_run0Rows.map Grid.ofRows
private theorem box18887_7_gram5_run0_eq : (box18887_7_gram3_right.bind (run row18887Orientation.signs 19 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471)) = box18887_7_gram5_run0 := by decide +kernel

private theorem box18887_7_gram5_run : box18887_7_gram3_right.bind (run row18887Orientation.signs 19 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471) = box18887_7_gram5_run0 :=
  box18887_7_gram5_run0_eq

def box18887_7_gram5 : Tree 12 := .close 19 0x3120217672a561a575a471a46574a174a25461a354837263425375a174a154a163a143a1a471
private theorem box18887_7_gram5_checked : box18887_7_gram5.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box18887_7_gram5_run (by decide +kernel)

def box18887_7_gram3 : Tree 12 := .split 7 0x423164b863a886b743a7b48787a3 1 10 (57801714977534) box18887_7_gram4 box18887_7_gram5
private theorem box18887_7_gram3_checked : box18887_7_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box18887_7_gram3_run box18887_7_gram3_left_eq box18887_7_gram3_right_eq box18887_7_gram4_checked box18887_7_gram5_checked

def box18887_7_gram1 : Tree 12 := .split 19 0x502121306120321021536052502121303210215321303210215321303210215343a121303210 3 10 (-166268036729688) box18887_7_gram2 box18887_7_gram3
private theorem box18887_7_gram1_checked : box18887_7_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_7_gram1_run box18887_7_gram1_left_eq box18887_7_gram1_right_eq box18887_7_gram2_checked box18887_7_gram3_checked

private def box18887_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b3625362b532b230b320321063a8b5a6b2a6b0846574a374a2b3b2632153ba43403163b0321064b863a843a886b743a7b487b08487a3b4a3ba7321536052502121303210))).map Grid.toRows)
private def box18887_7_gram6_run0 : Option (Grid 12) := box18887_7_gram6_run0Rows.map Grid.ofRows
private theorem box18887_7_gram6_run0_eq : (box18887_7_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b3625362b532b230b320321063a8b5a6b2a6b0846574a374a2b3b2632153ba43403163b0321064b863a843a886b743a7b487b08487a3b4a3ba7321536052502121303210)) = box18887_7_gram6_run0 := by decide +kernel

private def box18887_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_7_gram6_run0.bind (run row18887Orientation.signs 4 0xb853b543b3625362))).map Grid.toRows)
private def box18887_7_gram6_run32 : Option (Grid 12) := box18887_7_gram6_run32Rows.map Grid.ofRows
private theorem box18887_7_gram6_run32_eq : (box18887_7_gram6_run0.bind (run row18887Orientation.signs 4 0xb853b543b3625362)) = box18887_7_gram6_run32 := by decide +kernel

private theorem box18887_7_gram6_run : box18887_7_gram0_right.bind (run row18887Orientation.signs 36 0xb853b543b3625362b532b230b320321063a8b5a6b2a6b0846574a374a2b3b2632153ba43403163b0321064b863a843a886b743a7b487b08487a3b4a3ba7321536052502121303210) = box18887_7_gram6_run32 :=
  run_from_eq row18887Orientation.signs 32 4 0xb853b543b3625362b532b230b320321063a8b5a6b2a6b0846574a374a2b3b2632153ba43403163b0321064b863a843a886b743a7b487b08487a3b4a3ba7321536052502121303210 box18887_7_gram6_run0_eq (box18887_7_gram6_run32_eq)

def box18887_7_gram6 : Tree 12 := .close 36 0xb853b543b3625362b532b230b320321063a8b5a6b2a6b0846574a374a2b3b2632153ba43403163b0321064b863a843a886b743a7b487b08487a3b4a3ba7321536052502121303210
private theorem box18887_7_gram6_checked : box18887_7_gram6.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_7_gram6_run (by decide +kernel)

def box18887_7_gram0 : Tree 12 := .split 26 0xa374a174215375a174a154a143512130321064a575a491a4a174215374a121303210a174215342512130321074a961a7b08354a1 3 10 (-125792703065399) box18887_7_gram1 box18887_7_gram6
private theorem box18887_7_gram0_checked : box18887_7_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_7_start = true :=
  Tree.checkToFrom_split_eq box18887_7_gram0_run box18887_7_gram0_left_eq box18887_7_gram0_right_eq box18887_7_gram1_checked box18887_7_gram6_checked

def box18887_7 : CoherenceTree 12 := .box box18887_7_gram0

theorem box18887_7_checked : box18887_7.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18887_7_gram0)
    box18887_7_start_eq box18887_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
