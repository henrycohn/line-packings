module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18887Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18887 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18887_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18887Pattern row18887Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box18887_8_start : Option (Grid 12) := box18887_8_startRows.map Grid.ofRows
private theorem box18887_8_start_eq : (some (angleStart row18887Pattern row18887Cuts (206743370393976, 207112806300908))) = box18887_8_start := by decide +kernel

private def box18887_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_start.bind (run row18887Orientation.signs 32 0xa374215375a174a154a1a97143512130321064a575a491a4a1749174215374a154a1a97154712130321075a491a4a174215374a1a971a175b0833251213063203210))).map Grid.toRows)
private def box18887_8_gram0_run0 : Option (Grid 12) := box18887_8_gram0_run0Rows.map Grid.ofRows
private theorem box18887_8_gram0_run0_eq : (box18887_8_start.bind (run row18887Orientation.signs 32 0xa374215375a174a154a1a97143512130321064a575a491a4a1749174215374a154a1a97154712130321075a491a4a174215374a1a971a175b0833251213063203210)) = box18887_8_gram0_run0 := by decide +kernel

private def box18887_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_gram0_run0.bind (run row18887Orientation.signs 1 0xa374))).map Grid.toRows)
private def box18887_8_gram0_run32 : Option (Grid 12) := box18887_8_gram0_run32Rows.map Grid.ofRows
private theorem box18887_8_gram0_run32_eq : (box18887_8_gram0_run0.bind (run row18887Orientation.signs 1 0xa374)) = box18887_8_gram0_run32 := by decide +kernel

private theorem box18887_8_gram0_run : box18887_8_start.bind (run row18887Orientation.signs 33 0xa374215375a174a154a1a97143512130321064a575a491a4a1749174215374a154a1a97154712130321075a491a4a174215374a1a971a175b0833251213063203210) = box18887_8_gram0_run32 :=
  run_from_eq row18887Orientation.signs 32 1 0xa374215375a174a154a1a97143512130321064a575a491a4a1749174215374a154a1a97154712130321075a491a4a174215374a1a971a175b0833251213063203210 box18887_8_gram0_run0_eq (box18887_8_gram0_run32_eq)

private def box18887_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_8_gram0_run32 0 0 3 10 (-127535921732886) false).map Grid.toRows)
private def box18887_8_gram0_left : Option (Grid 12) := box18887_8_gram0_leftRows.map Grid.ofRows
private theorem box18887_8_gram0_left_eq : splitChild? row18887Orientation.signs box18887_8_gram0_run32 0 0 3 10 (-127535921732886) false = box18887_8_gram0_left := by decide +kernel

private def box18887_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_8_gram0_run32 0 0 3 10 (-127535921732886) true).map Grid.toRows)
private def box18887_8_gram0_right : Option (Grid 12) := box18887_8_gram0_rightRows.map Grid.ofRows
private theorem box18887_8_gram0_right_eq : splitChild? row18887Orientation.signs box18887_8_gram0_run32 0 0 3 10 (-127535921732886) true = box18887_8_gram0_right := by decide +kernel

private def box18887_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_gram0_left.bind (run row18887Orientation.signs 21 0x612060525021823021303210215332102130321021532130321021532130321021532130321021303210))).map Grid.toRows)
private def box18887_8_gram1_run0 : Option (Grid 12) := box18887_8_gram1_run0Rows.map Grid.ofRows
private theorem box18887_8_gram1_run0_eq : (box18887_8_gram0_left.bind (run row18887Orientation.signs 21 0x612060525021823021303210215332102130321021532130321021532130321021532130321021303210)) = box18887_8_gram1_run0 := by decide +kernel

private theorem box18887_8_gram1_run : box18887_8_gram0_left.bind (run row18887Orientation.signs 21 0x612060525021823021303210215332102130321021532130321021532130321021532130321021303210) = box18887_8_gram1_run0 :=
  box18887_8_gram1_run0_eq

private def box18887_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_8_gram1_run0 0 0 3 10 (-167324364016897) false).map Grid.toRows)
private def box18887_8_gram1_left : Option (Grid 12) := box18887_8_gram1_leftRows.map Grid.ofRows
private theorem box18887_8_gram1_left_eq : splitChild? row18887Orientation.signs box18887_8_gram1_run0 0 0 3 10 (-167324364016897) false = box18887_8_gram1_left := by decide +kernel

private def box18887_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18887Orientation.signs box18887_8_gram1_run0 0 0 3 10 (-167324364016897) true).map Grid.toRows)
private def box18887_8_gram1_right : Option (Grid 12) := box18887_8_gram1_rightRows.map Grid.ofRows
private theorem box18887_8_gram1_right_eq : splitChild? row18887Orientation.signs box18887_8_gram1_run0 0 0 3 10 (-167324364016897) true = box18887_8_gram1_right := by decide +kernel

private def box18887_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_gram1_left.bind (run row18887Orientation.signs 16 0x613063a8618781736352605286715031612053a8658787a381a361a3603263a1))).map Grid.toRows)
private def box18887_8_gram2_run0 : Option (Grid 12) := box18887_8_gram2_run0Rows.map Grid.ofRows
private theorem box18887_8_gram2_run0_eq : (box18887_8_gram1_left.bind (run row18887Orientation.signs 16 0x613063a8618781736352605286715031612053a8658787a381a361a3603263a1)) = box18887_8_gram2_run0 := by decide +kernel

private theorem box18887_8_gram2_run : box18887_8_gram1_left.bind (run row18887Orientation.signs 16 0x613063a8618781736352605286715031612053a8658787a381a361a3603263a1) = box18887_8_gram2_run0 :=
  box18887_8_gram2_run0_eq

def box18887_8_gram2 : Tree 12 := .close 16 0x613063a8618781736352605286715031612053a8658787a381a361a3603263a1
private theorem box18887_8_gram2_checked : box18887_8_gram2.checkToFrom row18887Orientation.signs (fun _ => false) box18887_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box18887_8_gram2_run (by decide +kernel)

private def box18887_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_gram1_right.bind (run row18887Orientation.signs 28 0x8253538285328250852082b6b2635082805263a1612082b6b263605263a1b2316120b1946574b193605264b863a886b793a76587b48787a3))).map Grid.toRows)
private def box18887_8_gram3_run0 : Option (Grid 12) := box18887_8_gram3_run0Rows.map Grid.ofRows
private theorem box18887_8_gram3_run0_eq : (box18887_8_gram1_right.bind (run row18887Orientation.signs 28 0x8253538285328250852082b6b2635082805263a1612082b6b263605263a1b2316120b1946574b193605264b863a886b793a76587b48787a3)) = box18887_8_gram3_run0 := by decide +kernel

private theorem box18887_8_gram3_run : box18887_8_gram1_right.bind (run row18887Orientation.signs 28 0x8253538285328250852082b6b2635082805263a1612082b6b263605263a1b2316120b1946574b193605264b863a886b793a76587b48787a3) = box18887_8_gram3_run0 :=
  box18887_8_gram3_run0_eq

def box18887_8_gram3 : Tree 12 := .close 28 0x8253538285328250852082b6b2635082805263a1612082b6b263605263a1b2316120b1946574b193605264b863a886b793a76587b48787a3
private theorem box18887_8_gram3_checked : box18887_8_gram3.checkToFrom row18887Orientation.signs (fun _ => false) box18887_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box18887_8_gram3_run (by decide +kernel)

def box18887_8_gram1 : Tree 12 := .split 21 0x612060525021823021303210215332102130321021532130321021532130321021532130321021303210 3 10 (-167324364016897) box18887_8_gram2 box18887_8_gram3
private theorem box18887_8_gram1_checked : box18887_8_gram1.checkToFrom row18887Orientation.signs (fun _ => false) box18887_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box18887_8_gram1_run box18887_8_gram1_left_eq box18887_8_gram1_right_eq box18887_8_gram2_checked box18887_8_gram3_checked

private def box18887_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b3625362b532b230b32063a8b5a6b2a6b0846574a374a2b3b263ba4363b0321064b863a843a886b743a7b487b08487a3b4a3ba83ba7321536052502121303210))).map Grid.toRows)
private def box18887_8_gram4_run0 : Option (Grid 12) := box18887_8_gram4_run0Rows.map Grid.ofRows
private theorem box18887_8_gram4_run0_eq : (box18887_8_gram0_right.bind (run row18887Orientation.signs 32 0xb853b543b3625362b532b230b32063a8b5a6b2a6b0846574a374a2b3b263ba4363b0321064b863a843a886b743a7b487b08487a3b4a3ba83ba7321536052502121303210)) = box18887_8_gram4_run0 := by decide +kernel

private def box18887_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18887_8_gram4_run0.bind (run row18887Orientation.signs 2 0xb853b543))).map Grid.toRows)
private def box18887_8_gram4_run32 : Option (Grid 12) := box18887_8_gram4_run32Rows.map Grid.ofRows
private theorem box18887_8_gram4_run32_eq : (box18887_8_gram4_run0.bind (run row18887Orientation.signs 2 0xb853b543)) = box18887_8_gram4_run32 := by decide +kernel

private theorem box18887_8_gram4_run : box18887_8_gram0_right.bind (run row18887Orientation.signs 34 0xb853b543b3625362b532b230b32063a8b5a6b2a6b0846574a374a2b3b263ba4363b0321064b863a843a886b743a7b487b08487a3b4a3ba83ba7321536052502121303210) = box18887_8_gram4_run32 :=
  run_from_eq row18887Orientation.signs 32 2 0xb853b543b3625362b532b230b32063a8b5a6b2a6b0846574a374a2b3b263ba4363b0321064b863a843a886b743a7b487b08487a3b4a3ba83ba7321536052502121303210 box18887_8_gram4_run0_eq (box18887_8_gram4_run32_eq)

def box18887_8_gram4 : Tree 12 := .close 34 0xb853b543b3625362b532b230b32063a8b5a6b2a6b0846574a374a2b3b263ba4363b0321064b863a843a886b743a7b487b08487a3b4a3ba83ba7321536052502121303210
private theorem box18887_8_gram4_checked : box18887_8_gram4.checkToFrom row18887Orientation.signs (fun _ => false) box18887_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box18887_8_gram4_run (by decide +kernel)

def box18887_8_gram0 : Tree 12 := .split 33 0xa374215375a174a154a1a97143512130321064a575a491a4a1749174215374a154a1a97154712130321075a491a4a174215374a1a971a175b0833251213063203210 3 10 (-127535921732886) box18887_8_gram1 box18887_8_gram4
private theorem box18887_8_gram0_checked : box18887_8_gram0.checkToFrom row18887Orientation.signs (fun _ => false) box18887_8_start = true :=
  Tree.checkToFrom_split_eq box18887_8_gram0_run box18887_8_gram0_left_eq box18887_8_gram0_right_eq box18887_8_gram1_checked box18887_8_gram4_checked

def box18887_8 : CoherenceTree 12 := .box box18887_8_gram0

theorem box18887_8_checked : box18887_8.withAngles row18887Pattern row18887Orientation.signs row18887Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18887Pattern) (s := row18887Orientation.signs) (cuts := row18887Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box18887_8_gram0)
    box18887_8_start_eq box18887_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
