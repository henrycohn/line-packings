module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12717_9_start : Option (Grid 12) := box12717_9_startRows.map Grid.ofRows
private theorem box12717_9_start_eq : (some (angleStart row12717Pattern row12717Cuts (207112806300908, 207482242207841))) = box12717_9_start := by decide +kernel

private def box12717_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_start.bind (run row12717Orientation.signs 15 0x213032109543914321303210539843989843954361a74395539421303210))).map Grid.toRows)
private def box12717_9_gram0_run0 : Option (Grid 12) := box12717_9_gram0_run0Rows.map Grid.ofRows
private theorem box12717_9_gram0_run0_eq : (box12717_9_start.bind (run row12717Orientation.signs 15 0x213032109543914321303210539843989843954361a74395539421303210)) = box12717_9_gram0_run0 := by decide +kernel

private theorem box12717_9_gram0_run : box12717_9_start.bind (run row12717Orientation.signs 15 0x213032109543914321303210539843989843954361a74395539421303210) = box12717_9_gram0_run0 :=
  box12717_9_gram0_run0_eq

private def box12717_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_9_gram0_run0 0 0 3 10 (-117818948235173) false).map Grid.toRows)
private def box12717_9_gram0_left : Option (Grid 12) := box12717_9_gram0_leftRows.map Grid.ofRows
private theorem box12717_9_gram0_left_eq : splitChild? row12717Orientation.signs box12717_9_gram0_run0 0 0 3 10 (-117818948235173) false = box12717_9_gram0_left := by decide +kernel

private def box12717_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_9_gram0_run0 0 0 3 10 (-117818948235173) true).map Grid.toRows)
private def box12717_9_gram0_right : Option (Grid 12) := box12717_9_gram0_rightRows.map Grid.ofRows
private theorem box12717_9_gram0_right_eq : splitChild? row12717Orientation.signs box12717_9_gram0_run0 0 0 3 10 (-117818948235173) true = box12717_9_gram0_right := by decide +kernel

private def box12717_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram0_left.bind (run row12717Orientation.signs 12 0xa19491a7a19491a7a19491a7a19491a7a19491a7a954a943))).map Grid.toRows)
private def box12717_9_gram1_run0 : Option (Grid 12) := box12717_9_gram1_run0Rows.map Grid.ofRows
private theorem box12717_9_gram1_run0_eq : (box12717_9_gram0_left.bind (run row12717Orientation.signs 12 0xa19491a7a19491a7a19491a7a19491a7a19491a7a954a943)) = box12717_9_gram1_run0 := by decide +kernel

private theorem box12717_9_gram1_run : box12717_9_gram0_left.bind (run row12717Orientation.signs 12 0xa19491a7a19491a7a19491a7a19491a7a19491a7a954a943) = box12717_9_gram1_run0 :=
  box12717_9_gram1_run0_eq

private def box12717_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_9_gram1_run0 0 0 3 10 (-162650595221507) false).map Grid.toRows)
private def box12717_9_gram1_left : Option (Grid 12) := box12717_9_gram1_leftRows.map Grid.ofRows
private theorem box12717_9_gram1_left_eq : splitChild? row12717Orientation.signs box12717_9_gram1_run0 0 0 3 10 (-162650595221507) false = box12717_9_gram1_left := by decide +kernel

private def box12717_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_9_gram1_run0 0 0 3 10 (-162650595221507) true).map Grid.toRows)
private def box12717_9_gram1_right : Option (Grid 12) := box12717_9_gram1_rightRows.map Grid.ofRows
private theorem box12717_9_gram1_right_eq : splitChild? row12717Orientation.signs box12717_9_gram1_run0 0 0 3 10 (-162650595221507) true = box12717_9_gram1_right := by decide +kernel

private def box12717_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram1_left.bind (run row12717Orientation.signs 32 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a19472a160a1612091a761a7a194a954718398439543814360a243a1539891a7a194a954a07395439143a043708187314031539891a787a38193a8439843814343a1))).map Grid.toRows)
private def box12717_9_gram2_run0 : Option (Grid 12) := box12717_9_gram2_run0Rows.map Grid.ofRows
private theorem box12717_9_gram2_run0_eq : (box12717_9_gram1_left.bind (run row12717Orientation.signs 32 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a19472a160a1612091a761a7a194a954718398439543814360a243a1539891a7a194a954a07395439143a043708187314031539891a787a38193a8439843814343a1)) = box12717_9_gram2_run0 := by decide +kernel

private def box12717_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram2_run0.bind (run row12717Orientation.signs 32 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a194))).map Grid.toRows)
private def box12717_9_gram2_run32 : Option (Grid 12) := box12717_9_gram2_run32Rows.map Grid.ofRows
private theorem box12717_9_gram2_run32_eq : (box12717_9_gram2_run0.bind (run row12717Orientation.signs 32 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a194)) = box12717_9_gram2_run32 := by decide +kernel

private def box12717_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram2_run32.bind (run row12717Orientation.signs 4 0x5192915295325132))).map Grid.toRows)
private def box12717_9_gram2_run64 : Option (Grid 12) := box12717_9_gram2_run64Rows.map Grid.ofRows
private theorem box12717_9_gram2_run64_eq : (box12717_9_gram2_run32.bind (run row12717Orientation.signs 4 0x5192915295325132)) = box12717_9_gram2_run64 := by decide +kernel

private theorem box12717_9_gram2_run : box12717_9_gram1_left.bind (run row12717Orientation.signs 68 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a19472a160a1612091a761a7a194a954718398439543814360a243a1539891a7a194a954a07395439143a043708187314031539891a787a38193a8439843814343a1) = box12717_9_gram2_run64 :=
  run_from_eq row12717Orientation.signs 32 36 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a19472a160a1612091a761a7a194a954718398439543814360a243a1539891a7a194a954a07395439143a043708187314031539891a787a38193a8439843814343a1 box12717_9_gram2_run0_eq (run_from_eq row12717Orientation.signs 32 4 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a194 box12717_9_gram2_run32_eq (box12717_9_gram2_run64_eq))

def box12717_9_gram2 : Tree 12 := .close 68 0x519291529532513292a13241a9212130321021a63295519442939263914361a296a163a143a192a1a6712130321021a69276a19461a296a1213061203210539891a721a692a5a19472a160a1612091a761a7a194a954718398439543814360a243a1539891a7a194a954a07395439143a043708187314031539891a787a38193a8439843814343a1
private theorem box12717_9_gram2_checked : box12717_9_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12717_9_gram2_run (by decide +kernel)

private def box12717_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram1_right.bind (run row12717Orientation.signs 4 0x9031914393a763a7))).map Grid.toRows)
private def box12717_9_gram3_run0 : Option (Grid 12) := box12717_9_gram3_run0Rows.map Grid.ofRows
private theorem box12717_9_gram3_run0_eq : (box12717_9_gram1_right.bind (run row12717Orientation.signs 4 0x9031914393a763a7)) = box12717_9_gram3_run0 := by decide +kernel

private theorem box12717_9_gram3_run : box12717_9_gram1_right.bind (run row12717Orientation.signs 4 0x9031914393a763a7) = box12717_9_gram3_run0 :=
  box12717_9_gram3_run0_eq

private def box12717_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_9_gram3_run0 0 0 3 4 (53777430059264) false).map Grid.toRows)
private def box12717_9_gram3_left : Option (Grid 12) := box12717_9_gram3_leftRows.map Grid.ofRows
private theorem box12717_9_gram3_left_eq : splitChild? row12717Orientation.signs box12717_9_gram3_run0 0 0 3 4 (53777430059264) false = box12717_9_gram3_left := by decide +kernel

private def box12717_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_9_gram3_run0 0 0 3 4 (53777430059264) true).map Grid.toRows)
private def box12717_9_gram3_right : Option (Grid 12) := box12717_9_gram3_rightRows.map Grid.ofRows
private theorem box12717_9_gram3_right_eq : splitChild? row12717Orientation.signs box12717_9_gram3_run0 0 0 3 4 (53777430059264) true = box12717_9_gram3_right := by decide +kernel

private def box12717_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram3_left.bind (run row12717Orientation.signs 31 0x321032a621a66384618386919681a6718631643161a0612091a7a194a954a0548193954360a221a053985098a054a0737093509398439143814390434031))).map Grid.toRows)
private def box12717_9_gram4_run0 : Option (Grid 12) := box12717_9_gram4_run0Rows.map Grid.ofRows
private theorem box12717_9_gram4_run0_eq : (box12717_9_gram3_left.bind (run row12717Orientation.signs 31 0x321032a621a66384618386919681a6718631643161a0612091a7a194a954a0548193954360a221a053985098a054a0737093509398439143814390434031)) = box12717_9_gram4_run0 := by decide +kernel

private theorem box12717_9_gram4_run : box12717_9_gram3_left.bind (run row12717Orientation.signs 31 0x321032a621a66384618386919681a6718631643161a0612091a7a194a954a0548193954360a221a053985098a054a0737093509398439143814390434031) = box12717_9_gram4_run0 :=
  box12717_9_gram4_run0_eq

def box12717_9_gram4 : Tree 12 := .close 31 0x321032a621a66384618386919681a6718631643161a0612091a7a194a954a0548193954360a221a053985098a054a0737093509398439143814390434031
private theorem box12717_9_gram4_checked : box12717_9_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box12717_9_gram4_run (by decide +kernel)

private def box12717_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram3_right.bind (run row12717Orientation.signs 1 0x9341))).map Grid.toRows)
private def box12717_9_gram5_run0 : Option (Grid 12) := box12717_9_gram5_run0Rows.map Grid.ofRows
private theorem box12717_9_gram5_run0_eq : (box12717_9_gram3_right.bind (run row12717Orientation.signs 1 0x9341)) = box12717_9_gram5_run0 := by decide +kernel

private theorem box12717_9_gram5_run : box12717_9_gram3_right.bind (run row12717Orientation.signs 1 0x9341) = box12717_9_gram5_run0 :=
  box12717_9_gram5_run0_eq

def box12717_9_gram5 : Tree 12 := .close 1 0x9341
private theorem box12717_9_gram5_checked : box12717_9_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12717_9_gram5_run (by decide +kernel)

def box12717_9_gram3 : Tree 12 := .split 4 0x9031914393a763a7 3 4 (53777430059264) box12717_9_gram4 box12717_9_gram5
private theorem box12717_9_gram3_checked : box12717_9_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12717_9_gram3_run box12717_9_gram3_left_eq box12717_9_gram3_right_eq box12717_9_gram4_checked box12717_9_gram5_checked

def box12717_9_gram1 : Tree 12 := .split 12 0xa19491a7a19491a7a19491a7a19491a7a19491a7a954a943 3 10 (-162650595221507) box12717_9_gram2 box12717_9_gram3
private theorem box12717_9_gram1_checked : box12717_9_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_9_gram1_run box12717_9_gram1_left_eq box12717_9_gram1_right_eq box12717_9_gram2_checked box12717_9_gram3_checked

private def box12717_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_9_gram0_right.bind (run row12717Orientation.signs 20 0x934191a743a55394a194a95495439143539891a743a5a3945394a9549843954343a5a394a954a953))).map Grid.toRows)
private def box12717_9_gram6_run0 : Option (Grid 12) := box12717_9_gram6_run0Rows.map Grid.ofRows
private theorem box12717_9_gram6_run0_eq : (box12717_9_gram0_right.bind (run row12717Orientation.signs 20 0x934191a743a55394a194a95495439143539891a743a5a3945394a9549843954343a5a394a954a953)) = box12717_9_gram6_run0 := by decide +kernel

private theorem box12717_9_gram6_run : box12717_9_gram0_right.bind (run row12717Orientation.signs 20 0x934191a743a55394a194a95495439143539891a743a5a3945394a9549843954343a5a394a954a953) = box12717_9_gram6_run0 :=
  box12717_9_gram6_run0_eq

def box12717_9_gram6 : Tree 12 := .close 20 0x934191a743a55394a194a95495439143539891a743a5a3945394a9549843954343a5a394a954a953
private theorem box12717_9_gram6_checked : box12717_9_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_9_gram6_run (by decide +kernel)

def box12717_9_gram0 : Tree 12 := .split 15 0x213032109543914321303210539843989843954361a74395539421303210 3 10 (-117818948235173) box12717_9_gram1 box12717_9_gram6
private theorem box12717_9_gram0_checked : box12717_9_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_9_start = true :=
  Tree.checkToFrom_split_eq box12717_9_gram0_run box12717_9_gram0_left_eq box12717_9_gram0_right_eq box12717_9_gram1_checked box12717_9_gram6_checked

def box12717_9 : CoherenceTree 12 := .box box12717_9_gram0

theorem box12717_9_checked : box12717_9.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12717_9_gram0)
    box12717_9_start_eq box12717_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
