module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box18887_9_start : Option (Grid 12) := box18887_9_startRows.map Grid.ofRows
private theorem box18887_9_start_eq : (some (angleStart row18887Pattern row18887Cuts (207112806300908, 207482242207841))) = box18887_9_start := by decide +kernel

private def box18887_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_start.bind (run row18887Orientation.signs 32 0x215321303210215321303210215321303210a374b193215375a143512130321086a991a4215354a1a9712130321091a4a1749174215374a1a9712130321091a4a174215374a12130321093b7a174b083215374a1a9714371))).map Grid.toRows)
private def box18887_9_gram0_run0 : Option (Grid 12) := box18887_9_gram0_run0Rows.map Grid.ofRows
private theorem box18887_9_gram0_run0_eq : (box18887_9_start.bind (run row18887Orientation.signs 32 0x215321303210215321303210215321303210a374b193215375a143512130321086a991a4215354a1a9712130321091a4a1749174215374a1a9712130321091a4a174215374a12130321093b7a174b083215374a1a9714371)) = box18887_9_gram0_run0 := by decide +kernel

private def box18887_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_gram0_run0.bind (run row18887Orientation.signs 12 0x215321303210215321303210215321303210a374b1932153))).map Grid.toRows)
private def box18887_9_gram0_run32 : Option (Grid 12) := box18887_9_gram0_run32Rows.map Grid.ofRows
private theorem box18887_9_gram0_run32_eq : (box18887_9_gram0_run0.bind (run row18887Orientation.signs 12 0x215321303210215321303210215321303210a374b1932153)) = box18887_9_gram0_run32 := by decide +kernel

private theorem box18887_9_gram0_run : box18887_9_start.bind (run row18887Orientation.signs 44 0x215321303210215321303210215321303210a374b193215375a143512130321086a991a4215354a1a9712130321091a4a1749174215374a1a9712130321091a4a174215374a12130321093b7a174b083215374a1a9714371) = box18887_9_gram0_run32 :=
  run_from_eq row18887Orientation.signs 32 12 0x215321303210215321303210215321303210a374b193215375a143512130321086a991a4215354a1a9712130321091a4a1749174215374a1a9712130321091a4a174215374a12130321093b7a174b083215374a1a9714371 box18887_9_gram0_run0_eq (box18887_9_gram0_run32_eq)

private def box18887_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_9_gram0_run32 0 0 3 10 (-129338373484123) false).map Grid.toRows)
private def box18887_9_gram0_left : Option (Grid 12) := box18887_9_gram0_leftRows.map Grid.ofRows
private theorem box18887_9_gram0_left_eq : splitChild? row18887Orientation.signs box18887_9_gram0_run32 0 0 3 10 (-129338373484123) false = box18887_9_gram0_left := by decide +kernel

private def box18887_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_9_gram0_run32 0 0 3 10 (-129338373484123) true).map Grid.toRows)
private def box18887_9_gram0_right : Option (Grid 12) := box18887_9_gram0_rightRows.map Grid.ofRows
private theorem box18887_9_gram0_right_eq : splitChild? row18887Orientation.signs box18887_9_gram0_run32 0 0 3 10 (-129338373484123) true = box18887_9_gram0_right := by decide +kernel

private def box18887_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_gram0_left.bind (run row18887Orientation.signs 13 0x63a1b2316120b193725360525021823063a893a7b194b49343a1))).map Grid.toRows)
private def box18887_9_gram1_run0 : Option (Grid 12) := box18887_9_gram1_run0Rows.map Grid.ofRows
private theorem box18887_9_gram1_run0_eq : (box18887_9_gram0_left.bind (run row18887Orientation.signs 13 0x63a1b2316120b193725360525021823063a893a7b194b49343a1)) = box18887_9_gram1_run0 := by decide +kernel

private theorem box18887_9_gram1_run : box18887_9_gram0_left.bind (run row18887Orientation.signs 13 0x63a1b2316120b193725360525021823063a893a7b194b49343a1) = box18887_9_gram1_run0 :=
  box18887_9_gram1_run0_eq

private def box18887_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_9_gram1_run0 0 0 3 10 (-168410307845982) false).map Grid.toRows)
private def box18887_9_gram1_left : Option (Grid 12) := box18887_9_gram1_leftRows.map Grid.ofRows
private theorem box18887_9_gram1_left_eq : splitChild? row18887Orientation.signs box18887_9_gram1_run0 0 0 3 10 (-168410307845982) false = box18887_9_gram1_left := by decide +kernel

private def box18887_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_9_gram1_run0 0 0 3 10 (-168410307845982) true).map Grid.toRows)
private def box18887_9_gram1_right : Option (Grid 12) := box18887_9_gram1_rightRows.map Grid.ofRows
private theorem box18887_9_gram1_right_eq : splitChild? row18887Orientation.signs box18887_9_gram1_run0 0 0 3 10 (-168410307845982) true = box18887_9_gram1_right := by decide +kernel

private def box18887_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_gram1_left.bind (run row18887Orientation.signs 19 0x82a6a285825386718271a26172306120a210618787a381a361a3a1737043603263a143a1a031))).map Grid.toRows)
private def box18887_9_gram2_run0 : Option (Grid 12) := box18887_9_gram2_run0Rows.map Grid.ofRows
private theorem box18887_9_gram2_run0_eq : (box18887_9_gram1_left.bind (run row18887Orientation.signs 19 0x82a6a285825386718271a26172306120a210618787a381a361a3a1737043603263a143a1a031)) = box18887_9_gram2_run0 := by decide +kernel

private theorem box18887_9_gram2_run : box18887_9_gram1_left.bind (run row18887Orientation.signs 19 0x82a6a285825386718271a26172306120a210618787a381a361a3a1737043603263a143a1a031) = box18887_9_gram2_run0 :=
  box18887_9_gram2_run0_eq

def box18887_9_gram2 : Tree 12 := .close 19 0x82a6a285825386718271a26172306120a210618787a381a361a3a1737043603263a143a1a031
private theorem box18887_9_gram2_checked : box18887_9_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box18887_9_gram2_run (by decide +kernel)

private def box18887_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_gram1_right.bind (run row18887Orientation.signs 23 0x40b8b085b45350828052b5328230b5208520321082b6b08421b3b193b263b063605263a886b793a76587b48787a3))).map Grid.toRows)
private def box18887_9_gram3_run0 : Option (Grid 12) := box18887_9_gram3_run0Rows.map Grid.ofRows
private theorem box18887_9_gram3_run0_eq : (box18887_9_gram1_right.bind (run row18887Orientation.signs 23 0x40b8b085b45350828052b5328230b5208520321082b6b08421b3b193b263b063605263a886b793a76587b48787a3)) = box18887_9_gram3_run0 := by decide +kernel

private theorem box18887_9_gram3_run : box18887_9_gram1_right.bind (run row18887Orientation.signs 23 0x40b8b085b45350828052b5328230b5208520321082b6b08421b3b193b263b063605263a886b793a76587b48787a3) = box18887_9_gram3_run0 :=
  box18887_9_gram3_run0_eq

def box18887_9_gram3 : Tree 12 := .close 23 0x40b8b085b45350828052b5328230b5208520321082b6b08421b3b193b263b063605263a886b793a76587b48787a3
private theorem box18887_9_gram3_checked : box18887_9_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_9_gram3_run (by decide +kernel)

def box18887_9_gram1 : Tree 12 := .split 13 0x63a1b2316120b193725360525021823063a893a7b194b49343a1 3 10 (-168410307845982) box18887_9_gram2 box18887_9_gram3
private theorem box18887_9_gram1_checked : box18887_9_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_9_gram1_run box18887_9_gram1_left_eq box18887_9_gram1_right_eq box18887_9_gram2_checked box18887_9_gram3_checked

private def box18887_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_gram0_right.bind (run row18887Orientation.signs 32 0xb543b532b580b2308520b32082b6b5a6b2a6b084a2b3b263ba435431b2318231502163b082302130321063a843a886b743a7b487b194b084817487a3b4a3ba83ba7321536052502121303210))).map Grid.toRows)
private def box18887_9_gram4_run0 : Option (Grid 12) := box18887_9_gram4_run0Rows.map Grid.ofRows
private theorem box18887_9_gram4_run0_eq : (box18887_9_gram0_right.bind (run row18887Orientation.signs 32 0xb543b532b580b2308520b32082b6b5a6b2a6b084a2b3b263ba435431b2318231502163b082302130321063a843a886b743a7b487b194b084817487a3b4a3ba83ba7321536052502121303210)) = box18887_9_gram4_run0 := by decide +kernel

private def box18887_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_9_gram4_run0.bind (run row18887Orientation.signs 6 0xb543b532b580b2308520b320))).map Grid.toRows)
private def box18887_9_gram4_run32 : Option (Grid 12) := box18887_9_gram4_run32Rows.map Grid.ofRows
private theorem box18887_9_gram4_run32_eq : (box18887_9_gram4_run0.bind (run row18887Orientation.signs 6 0xb543b532b580b2308520b320)) = box18887_9_gram4_run32 := by decide +kernel

private theorem box18887_9_gram4_run : box18887_9_gram0_right.bind (run row18887Orientation.signs 38 0xb543b532b580b2308520b32082b6b5a6b2a6b084a2b3b263ba435431b2318231502163b082302130321063a843a886b743a7b487b194b084817487a3b4a3ba83ba7321536052502121303210) = box18887_9_gram4_run32 :=
  run_from_eq row18887Orientation.signs 32 6 0xb543b532b580b2308520b32082b6b5a6b2a6b084a2b3b263ba435431b2318231502163b082302130321063a843a886b743a7b487b194b084817487a3b4a3ba83ba7321536052502121303210 box18887_9_gram4_run0_eq (box18887_9_gram4_run32_eq)

def box18887_9_gram4 : Tree 12 := .close 38 0xb543b532b580b2308520b32082b6b5a6b2a6b084a2b3b263ba435431b2318231502163b082302130321063a843a886b743a7b487b194b084817487a3b4a3ba83ba7321536052502121303210
private theorem box18887_9_gram4_checked : box18887_9_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_9_gram4_run (by decide +kernel)

def box18887_9_gram0 : Tree 12 := .split 44 0x215321303210215321303210215321303210a374b193215375a143512130321086a991a4215354a1a9712130321091a4a1749174215374a1a9712130321091a4a174215374a12130321093b7a174b083215374a1a9714371 3 10 (-129338373484123) box18887_9_gram1 box18887_9_gram4
private theorem box18887_9_gram0_checked : box18887_9_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_9_start = true :=
  Tree.checkToFrom_split_eq box18887_9_gram0_run box18887_9_gram0_left_eq box18887_9_gram0_right_eq box18887_9_gram1_checked box18887_9_gram4_checked

def box18887_9 : CoherenceTree 12 := .box box18887_9_gram0

theorem box18887_9_checked : box18887_9.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box18887_9_gram0)
    box18887_9_start_eq box18887_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
