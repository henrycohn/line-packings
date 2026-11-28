module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22773Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22773 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22773_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22773Pattern row22773Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22773_7_start : Option (Grid 12) := box22773_7_startRows.map Grid.ofRows
private theorem box22773_7_start_eq : (some (angleStart row22773Pattern row22773Cuts (206743370393976, 207112806300908))) = box22773_7_start := by decide +kernel

private def box22773_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_start.bind (run row22773Orientation.signs 32 0xb17521537532b78121303210b175215321303210215350312130321021537532b78153712130321073852153537121303210738521535371213032107385215353715021843021303210ba85738521538571537173516490439021303210))).map Grid.toRows)
private def box22773_7_gram0_run0 : Option (Grid 12) := box22773_7_gram0_run0Rows.map Grid.ofRows
private theorem box22773_7_gram0_run0_eq : (box22773_7_start.bind (run row22773Orientation.signs 32 0xb17521537532b78121303210b175215321303210215350312130321021537532b78153712130321073852153537121303210738521535371213032107385215353715021843021303210ba85738521538571537173516490439021303210)) = box22773_7_gram0_run0 := by decide +kernel

private def box22773_7_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram0_run0.bind (run row22773Orientation.signs 15 0xb17521537532b78121303210b17521532130321021535031213032102153))).map Grid.toRows)
private def box22773_7_gram0_run32 : Option (Grid 12) := box22773_7_gram0_run32Rows.map Grid.ofRows
private theorem box22773_7_gram0_run32_eq : (box22773_7_gram0_run0.bind (run row22773Orientation.signs 15 0xb17521537532b78121303210b17521532130321021535031213032102153)) = box22773_7_gram0_run32 := by decide +kernel

private theorem box22773_7_gram0_run : box22773_7_start.bind (run row22773Orientation.signs 47 0xb17521537532b78121303210b175215321303210215350312130321021537532b78153712130321073852153537121303210738521535371213032107385215353715021843021303210ba85738521538571537173516490439021303210) = box22773_7_gram0_run32 :=
  run_from_eq row22773Orientation.signs 32 15 0xb17521537532b78121303210b175215321303210215350312130321021537532b78153712130321073852153537121303210738521535371213032107385215353715021843021303210ba85738521538571537173516490439021303210 box22773_7_gram0_run0_eq (box22773_7_gram0_run32_eq)

private def box22773_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_7_gram0_run32 0 0 4 8 (-114329237705139) false).map Grid.toRows)
private def box22773_7_gram0_left : Option (Grid 12) := box22773_7_gram0_leftRows.map Grid.ofRows
private theorem box22773_7_gram0_left_eq : splitChild? row22773Orientation.signs box22773_7_gram0_run32 0 0 4 8 (-114329237705139) false = box22773_7_gram0_left := by decide +kernel

private def box22773_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_7_gram0_run32 0 0 4 8 (-114329237705139) true).map Grid.toRows)
private def box22773_7_gram0_right : Option (Grid 12) := box22773_7_gram0_rightRows.map Grid.ofRows
private theorem box22773_7_gram0_right_eq : splitChild? row22773Orientation.signs box22773_7_gram0_run32 0 0 4 8 (-114329237705139) true = box22773_7_gram0_right := by decide +kernel

private def box22773_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram0_left.bind (run row22773Orientation.signs 17 0xb487b7a4a78484b1a7b8b7a8b4a8ba85a784a73284b18571b4a871b484b1b481b4a8))).map Grid.toRows)
private def box22773_7_gram1_run0 : Option (Grid 12) := box22773_7_gram1_run0Rows.map Grid.ofRows
private theorem box22773_7_gram1_run0_eq : (box22773_7_gram0_left.bind (run row22773Orientation.signs 17 0xb487b7a4a78484b1a7b8b7a8b4a8ba85a784a73284b18571b4a871b484b1b481b4a8)) = box22773_7_gram1_run0 := by decide +kernel

private theorem box22773_7_gram1_run : box22773_7_gram0_left.bind (run row22773Orientation.signs 17 0xb487b7a4a78484b1a7b8b7a8b4a8ba85a784a73284b18571b4a871b484b1b481b4a8) = box22773_7_gram1_run0 :=
  box22773_7_gram1_run0_eq

def box22773_7_gram1 : Tree 12 := .close 17 0xb487b7a4a78484b1a7b8b7a8b4a8ba85a784a73284b18571b4a871b484b1b481b4a8
private theorem box22773_7_gram1_checked : box22773_7_gram1.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box22773_7_gram1_run (by decide +kernel)

private def box22773_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram0_right.bind (run row22773Orientation.signs 32 0x43a2b052b25192a0213032104287a6b58253b051a05121303210a1b5b17521537532b781213032108475b175a17554a321537532b781435121303210a7b85487b175a78421537532b78121303210))).map Grid.toRows)
private def box22773_7_gram2_run0 : Option (Grid 12) := box22773_7_gram2_run0Rows.map Grid.ofRows
private theorem box22773_7_gram2_run0_eq : (box22773_7_gram0_right.bind (run row22773Orientation.signs 32 0x43a2b052b25192a0213032104287a6b58253b051a05121303210a1b5b17521537532b781213032108475b175a17554a321537532b781435121303210a7b85487b175a78421537532b78121303210)) = box22773_7_gram2_run0 := by decide +kernel

private def box22773_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram2_run0.bind (run row22773Orientation.signs 7 0x43a2b052b25192a0213032104287))).map Grid.toRows)
private def box22773_7_gram2_run32 : Option (Grid 12) := box22773_7_gram2_run32Rows.map Grid.ofRows
private theorem box22773_7_gram2_run32_eq : (box22773_7_gram2_run0.bind (run row22773Orientation.signs 7 0x43a2b052b25192a0213032104287)) = box22773_7_gram2_run32 := by decide +kernel

private theorem box22773_7_gram2_run : box22773_7_gram0_right.bind (run row22773Orientation.signs 39 0x43a2b052b25192a0213032104287a6b58253b051a05121303210a1b5b17521537532b781213032108475b175a17554a321537532b781435121303210a7b85487b175a78421537532b78121303210) = box22773_7_gram2_run32 :=
  run_from_eq row22773Orientation.signs 32 7 0x43a2b052b25192a0213032104287a6b58253b051a05121303210a1b5b17521537532b781213032108475b175a17554a321537532b781435121303210a7b85487b175a78421537532b78121303210 box22773_7_gram2_run0_eq (box22773_7_gram2_run32_eq)

private def box22773_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_7_gram2_run32 0 0 3 4 (112988083388099) false).map Grid.toRows)
private def box22773_7_gram2_left : Option (Grid 12) := box22773_7_gram2_leftRows.map Grid.ofRows
private theorem box22773_7_gram2_left_eq : splitChild? row22773Orientation.signs box22773_7_gram2_run32 0 0 3 4 (112988083388099) false = box22773_7_gram2_left := by decide +kernel

private def box22773_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_7_gram2_run32 0 0 3 4 (112988083388099) true).map Grid.toRows)
private def box22773_7_gram2_right : Option (Grid 12) := box22773_7_gram2_rightRows.map Grid.ofRows
private theorem box22773_7_gram2_right_eq : splitChild? row22773Orientation.signs box22773_7_gram2_run32 0 0 3 4 (112988083388099) true = box22773_7_gram2_right := by decide +kernel

private def box22773_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram2_left.bind (run row22773Orientation.signs 9 0xb052b296b941b4606490b4a5914354314031))).map Grid.toRows)
private def box22773_7_gram3_run0 : Option (Grid 12) := box22773_7_gram3_run0Rows.map Grid.ofRows
private theorem box22773_7_gram3_run0_eq : (box22773_7_gram2_left.bind (run row22773Orientation.signs 9 0xb052b296b941b4606490b4a5914354314031)) = box22773_7_gram3_run0 := by decide +kernel

private theorem box22773_7_gram3_run : box22773_7_gram2_left.bind (run row22773Orientation.signs 9 0xb052b296b941b4606490b4a5914354314031) = box22773_7_gram3_run0 :=
  box22773_7_gram3_run0_eq

private def box22773_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_7_gram3_run0 0 0 3 4 (82124611058826) false).map Grid.toRows)
private def box22773_7_gram3_left : Option (Grid 12) := box22773_7_gram3_leftRows.map Grid.ofRows
private theorem box22773_7_gram3_left_eq : splitChild? row22773Orientation.signs box22773_7_gram3_run0 0 0 3 4 (82124611058826) false = box22773_7_gram3_left := by decide +kernel

private def box22773_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22773Orientation.signs box22773_7_gram3_run0 0 0 3 4 (82124611058826) true).map Grid.toRows)
private def box22773_7_gram3_right : Option (Grid 12) := box22773_7_gram3_rightRows.map Grid.ofRows
private theorem box22773_7_gram3_right_eq : splitChild? row22773Orientation.signs box22773_7_gram3_run0 0 0 3 4 (82124611058826) true = box22773_7_gram3_right := by decide +kernel

private def box22773_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram3_left.bind (run row22773Orientation.signs 6 0x40b6b4a5b0434051b3415431))).map Grid.toRows)
private def box22773_7_gram4_run0 : Option (Grid 12) := box22773_7_gram4_run0Rows.map Grid.ofRows
private theorem box22773_7_gram4_run0_eq : (box22773_7_gram3_left.bind (run row22773Orientation.signs 6 0x40b6b4a5b0434051b3415431)) = box22773_7_gram4_run0 := by decide +kernel

private theorem box22773_7_gram4_run : box22773_7_gram3_left.bind (run row22773Orientation.signs 6 0x40b6b4a5b0434051b3415431) = box22773_7_gram4_run0 :=
  box22773_7_gram4_run0_eq

def box22773_7_gram4 : Tree 12 := .close 6 0x40b6b4a5b0434051b3415431
private theorem box22773_7_gram4_checked : box22773_7_gram4.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box22773_7_gram4_run (by decide +kernel)

private def box22773_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram3_right.bind (run row22773Orientation.signs 18 0xa62060a9a0b6a096a6b560b4b083605250b165b0a940a640b34080b4b064a043b3414031))).map Grid.toRows)
private def box22773_7_gram5_run0 : Option (Grid 12) := box22773_7_gram5_run0Rows.map Grid.ofRows
private theorem box22773_7_gram5_run0_eq : (box22773_7_gram3_right.bind (run row22773Orientation.signs 18 0xa62060a9a0b6a096a6b560b4b083605250b165b0a940a640b34080b4b064a043b3414031)) = box22773_7_gram5_run0 := by decide +kernel

private theorem box22773_7_gram5_run : box22773_7_gram3_right.bind (run row22773Orientation.signs 18 0xa62060a9a0b6a096a6b560b4b083605250b165b0a940a640b34080b4b064a043b3414031) = box22773_7_gram5_run0 :=
  box22773_7_gram5_run0_eq

def box22773_7_gram5 : Tree 12 := .close 18 0xa62060a9a0b6a096a6b560b4b083605250b165b0a940a640b34080b4b064a043b3414031
private theorem box22773_7_gram5_checked : box22773_7_gram5.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box22773_7_gram5_run (by decide +kernel)

def box22773_7_gram3 : Tree 12 := .split 9 0xb052b296b941b4606490b4a5914354314031 3 4 (82124611058826) box22773_7_gram4 box22773_7_gram5
private theorem box22773_7_gram3_checked : box22773_7_gram3.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box22773_7_gram3_run box22773_7_gram3_left_eq box22773_7_gram3_right_eq box22773_7_gram4_checked box22773_7_gram5_checked

private def box22773_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22773_7_gram2_right.bind (run row22773Orientation.signs 32 0x312032a9a3b892a6a6b521b5b26465b2b3a2a940a640b2a6b296a6b5a04365a2b941b3414031b460a6409240b4a554a342a391a3914343a2a341543142314031))).map Grid.toRows)
private def box22773_7_gram6_run0 : Option (Grid 12) := box22773_7_gram6_run0Rows.map Grid.ofRows
private theorem box22773_7_gram6_run0_eq : (box22773_7_gram2_right.bind (run row22773Orientation.signs 32 0x312032a9a3b892a6a6b521b5b26465b2b3a2a940a640b2a6b296a6b5a04365a2b941b3414031b460a6409240b4a554a342a391a3914343a2a341543142314031)) = box22773_7_gram6_run0 := by decide +kernel

private theorem box22773_7_gram6_run : box22773_7_gram2_right.bind (run row22773Orientation.signs 32 0x312032a9a3b892a6a6b521b5b26465b2b3a2a940a640b2a6b296a6b5a04365a2b941b3414031b460a6409240b4a554a342a391a3914343a2a341543142314031) = box22773_7_gram6_run0 :=
  box22773_7_gram6_run0_eq

def box22773_7_gram6 : Tree 12 := .close 32 0x312032a9a3b892a6a6b521b5b26465b2b3a2a940a640b2a6b296a6b5a04365a2b941b3414031b460a6409240b4a554a342a391a3914343a2a341543142314031
private theorem box22773_7_gram6_checked : box22773_7_gram6.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box22773_7_gram6_run (by decide +kernel)

def box22773_7_gram2 : Tree 12 := .split 39 0x43a2b052b25192a0213032104287a6b58253b051a05121303210a1b5b17521537532b781213032108475b175a17554a321537532b781435121303210a7b85487b175a78421537532b78121303210 3 4 (112988083388099) box22773_7_gram3 box22773_7_gram6
private theorem box22773_7_gram2_checked : box22773_7_gram2.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box22773_7_gram2_run box22773_7_gram2_left_eq box22773_7_gram2_right_eq box22773_7_gram3_checked box22773_7_gram6_checked

def box22773_7_gram0 : Tree 12 := .split 47 0xb17521537532b78121303210b175215321303210215350312130321021537532b78153712130321073852153537121303210738521535371213032107385215353715021843021303210ba85738521538571537173516490439021303210 4 8 (-114329237705139) box22773_7_gram1 box22773_7_gram2
private theorem box22773_7_gram0_checked : box22773_7_gram0.checkToFrom row22773Orientation.signs (fun _ => false) box22773_7_start = true :=
  Tree.checkToFrom_split_eq box22773_7_gram0_run box22773_7_gram0_left_eq box22773_7_gram0_right_eq box22773_7_gram1_checked box22773_7_gram2_checked

def box22773_7 : CoherenceTree 12 := .box box22773_7_gram0

theorem box22773_7_checked : box22773_7.withAngles row22773Pattern row22773Orientation.signs row22773Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22773Pattern) (s := row22773Orientation.signs) (cuts := row22773Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22773_7_gram0)
    box22773_7_start_eq box22773_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
