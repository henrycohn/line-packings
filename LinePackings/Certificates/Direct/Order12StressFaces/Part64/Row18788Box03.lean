module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18788 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18788_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18788Pattern row18788Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box18788_3_start : Option (Grid 12) := box18788_3_startRows.map Grid.ofRows
private theorem box18788_3_start_eq : (some (angleStart row18788Pattern row18788Cuts (204896190859312, 205265626766245))) = box18788_3_start := by decide +kernel

private def box18788_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_start.bind (run row18788Orientation.signs 10 0x6152653232102153213032106153215321303210))).map Grid.toRows)
private def box18788_3_gram0_run0 : Option (Grid 12) := box18788_3_gram0_run0Rows.map Grid.ofRows
private theorem box18788_3_gram0_run0_eq : (box18788_3_start.bind (run row18788Orientation.signs 10 0x6152653232102153213032106153215321303210)) = box18788_3_gram0_run0 := by decide +kernel

private theorem box18788_3_gram0_run : box18788_3_start.bind (run row18788Orientation.signs 10 0x6152653232102153213032106153215321303210) = box18788_3_gram0_run0 :=
  box18788_3_gram0_run0_eq

private def box18788_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram0_run0 0 0 4 5 (113378073571005) false).map Grid.toRows)
private def box18788_3_gram0_left : Option (Grid 12) := box18788_3_gram0_leftRows.map Grid.ofRows
private theorem box18788_3_gram0_left_eq : splitChild? row18788Orientation.signs box18788_3_gram0_run0 0 0 4 5 (113378073571005) false = box18788_3_gram0_left := by decide +kernel

private def box18788_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram0_run0 0 0 4 5 (113378073571005) true).map Grid.toRows)
private def box18788_3_gram0_right : Option (Grid 12) := box18788_3_gram0_rightRows.map Grid.ofRows
private theorem box18788_3_gram0_right_eq : splitChild? row18788Orientation.signs box18788_3_gram0_run0 0 0 4 5 (113378073571005) true = box18788_3_gram0_right := by decide +kernel

private def box18788_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram0_left.bind (run row18788Orientation.signs 30 0x643161843210816361329051643193215021213032104365618481632153653261322130321098532153934121303210819491546453215343512130))).map Grid.toRows)
private def box18788_3_gram1_run0 : Option (Grid 12) := box18788_3_gram1_run0Rows.map Grid.ofRows
private theorem box18788_3_gram1_run0_eq : (box18788_3_gram0_left.bind (run row18788Orientation.signs 30 0x643161843210816361329051643193215021213032104365618481632153653261322130321098532153934121303210819491546453215343512130)) = box18788_3_gram1_run0 := by decide +kernel

private theorem box18788_3_gram1_run : box18788_3_gram0_left.bind (run row18788Orientation.signs 30 0x643161843210816361329051643193215021213032104365618481632153653261322130321098532153934121303210819491546453215343512130) = box18788_3_gram1_run0 :=
  box18788_3_gram1_run0_eq

private def box18788_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram1_run0 0 0 3 4 (150435555940512) false).map Grid.toRows)
private def box18788_3_gram1_left : Option (Grid 12) := box18788_3_gram1_leftRows.map Grid.ofRows
private theorem box18788_3_gram1_left_eq : splitChild? row18788Orientation.signs box18788_3_gram1_run0 0 0 3 4 (150435555940512) false = box18788_3_gram1_left := by decide +kernel

private def box18788_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram1_run0 0 0 3 4 (150435555940512) true).map Grid.toRows)
private def box18788_3_gram1_right : Option (Grid 12) := box18788_3_gram1_rightRows.map Grid.ofRows
private theorem box18788_3_gram1_right_eq : splitChild? row18788Orientation.signs box18788_3_gram1_run0 0 0 3 4 (150435555940512) true = box18788_3_gram1_right := by decide +kernel

private def box18788_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram1_left.bind (run row18788Orientation.signs 30 0x543253413241423143214260213032104365608442632163645365326032403132104286436582656184635485935463645321538143653293415341))).map Grid.toRows)
private def box18788_3_gram2_run0 : Option (Grid 12) := box18788_3_gram2_run0Rows.map Grid.ofRows
private theorem box18788_3_gram2_run0_eq : (box18788_3_gram1_left.bind (run row18788Orientation.signs 30 0x543253413241423143214260213032104365608442632163645365326032403132104286436582656184635485935463645321538143653293415341)) = box18788_3_gram2_run0 := by decide +kernel

private theorem box18788_3_gram2_run : box18788_3_gram1_left.bind (run row18788Orientation.signs 30 0x543253413241423143214260213032104365608442632163645365326032403132104286436582656184635485935463645321538143653293415341) = box18788_3_gram2_run0 :=
  box18788_3_gram2_run0_eq

def box18788_3_gram2 : Tree 12 := .close 30 0x543253413241423143214260213032104365608442632163645365326032403132104286436582656184635485935463645321538143653293415341
private theorem box18788_3_gram2_checked : box18788_3_gram2.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box18788_3_gram2_run (by decide +kernel)

private def box18788_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram1_right.bind (run row18788Orientation.signs 32 0x428682648293925393423261643142319321632198402130321042866184829381632163925393429042613242319321213032104286618482932163643198406184814393414031))).map Grid.toRows)
private def box18788_3_gram3_run0 : Option (Grid 12) := box18788_3_gram3_run0Rows.map Grid.ofRows
private theorem box18788_3_gram3_run0_eq : (box18788_3_gram1_right.bind (run row18788Orientation.signs 32 0x428682648293925393423261643142319321632198402130321042866184829381632163925393429042613242319321213032104286618482932163643198406184814393414031)) = box18788_3_gram3_run0 := by decide +kernel

private def box18788_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram3_run0.bind (run row18788Orientation.signs 4 0x4286826482939253))).map Grid.toRows)
private def box18788_3_gram3_run32 : Option (Grid 12) := box18788_3_gram3_run32Rows.map Grid.ofRows
private theorem box18788_3_gram3_run32_eq : (box18788_3_gram3_run0.bind (run row18788Orientation.signs 4 0x4286826482939253)) = box18788_3_gram3_run32 := by decide +kernel

private theorem box18788_3_gram3_run : box18788_3_gram1_right.bind (run row18788Orientation.signs 36 0x428682648293925393423261643142319321632198402130321042866184829381632163925393429042613242319321213032104286618482932163643198406184814393414031) = box18788_3_gram3_run32 :=
  run_from_eq row18788Orientation.signs 32 4 0x428682648293925393423261643142319321632198402130321042866184829381632163925393429042613242319321213032104286618482932163643198406184814393414031 box18788_3_gram3_run0_eq (box18788_3_gram3_run32_eq)

def box18788_3_gram3 : Tree 12 := .close 36 0x428682648293925393423261643142319321632198402130321042866184829381632163925393429042613242319321213032104286618482932163643198406184814393414031
private theorem box18788_3_gram3_checked : box18788_3_gram3.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box18788_3_gram3_run (by decide +kernel)

def box18788_3_gram1 : Tree 12 := .split 30 0x643161843210816361329051643193215021213032104365618481632153653261322130321098532153934121303210819491546453215343512130 3 4 (150435555940512) box18788_3_gram2 box18788_3_gram3
private theorem box18788_3_gram1_checked : box18788_3_gram1.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18788_3_gram1_run box18788_3_gram1_left_eq box18788_3_gram1_right_eq box18788_3_gram2_checked box18788_3_gram3_checked

private def box18788_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram0_right.bind (run row18788Orientation.signs 21 0x816391526132502121303210215321303210425321536032213032102153213032104385215321304210))).map Grid.toRows)
private def box18788_3_gram4_run0 : Option (Grid 12) := box18788_3_gram4_run0Rows.map Grid.ofRows
private theorem box18788_3_gram4_run0_eq : (box18788_3_gram0_right.bind (run row18788Orientation.signs 21 0x816391526132502121303210215321303210425321536032213032102153213032104385215321304210)) = box18788_3_gram4_run0 := by decide +kernel

private theorem box18788_3_gram4_run : box18788_3_gram0_right.bind (run row18788Orientation.signs 21 0x816391526132502121303210215321303210425321536032213032102153213032104385215321304210) = box18788_3_gram4_run0 :=
  box18788_3_gram4_run0_eq

private def box18788_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram4_run0 0 0 3 4 (134137315727048) false).map Grid.toRows)
private def box18788_3_gram4_left : Option (Grid 12) := box18788_3_gram4_leftRows.map Grid.ofRows
private theorem box18788_3_gram4_left_eq : splitChild? row18788Orientation.signs box18788_3_gram4_run0 0 0 3 4 (134137315727048) false = box18788_3_gram4_left := by decide +kernel

private def box18788_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram4_run0 0 0 3 4 (134137315727048) true).map Grid.toRows)
private def box18788_3_gram4_right : Option (Grid 12) := box18788_3_gram4_rightRows.map Grid.ofRows
private theorem box18788_3_gram4_right_eq : splitChild? row18788Orientation.signs box18788_3_gram4_run0 0 0 3 4 (134137315727048) true = box18788_3_gram4_right := by decide +kernel

private def box18788_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram4_left.bind (run row18788Orientation.signs 2 0x98539341))).map Grid.toRows)
private def box18788_3_gram5_run0 : Option (Grid 12) := box18788_3_gram5_run0Rows.map Grid.ofRows
private theorem box18788_3_gram5_run0_eq : (box18788_3_gram4_left.bind (run row18788Orientation.signs 2 0x98539341)) = box18788_3_gram5_run0 := by decide +kernel

private theorem box18788_3_gram5_run : box18788_3_gram4_left.bind (run row18788Orientation.signs 2 0x98539341) = box18788_3_gram5_run0 :=
  box18788_3_gram5_run0_eq

private def box18788_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram5_run0 0 0 4 5 (155302218511552) false).map Grid.toRows)
private def box18788_3_gram5_left : Option (Grid 12) := box18788_3_gram5_leftRows.map Grid.ofRows
private theorem box18788_3_gram5_left_eq : splitChild? row18788Orientation.signs box18788_3_gram5_run0 0 0 4 5 (155302218511552) false = box18788_3_gram5_left := by decide +kernel

private def box18788_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram5_run0 0 0 4 5 (155302218511552) true).map Grid.toRows)
private def box18788_3_gram5_right : Option (Grid 12) := box18788_3_gram5_rightRows.map Grid.ofRows
private theorem box18788_3_gram5_right_eq : splitChild? row18788Orientation.signs box18788_3_gram5_run0 0 0 4 5 (155302218511552) true = box18788_3_gram5_right := by decide +kernel

private def box18788_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram5_left.bind (run row18788Orientation.signs 7 0x9840908590518540618464534051))).map Grid.toRows)
private def box18788_3_gram6_run0 : Option (Grid 12) := box18788_3_gram6_run0Rows.map Grid.ofRows
private theorem box18788_3_gram6_run0_eq : (box18788_3_gram5_left.bind (run row18788Orientation.signs 7 0x9840908590518540618464534051)) = box18788_3_gram6_run0 := by decide +kernel

private theorem box18788_3_gram6_run : box18788_3_gram5_left.bind (run row18788Orientation.signs 7 0x9840908590518540618464534051) = box18788_3_gram6_run0 :=
  box18788_3_gram6_run0_eq

private def box18788_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram6_run0 0 0 3 4 (98573160207450) false).map Grid.toRows)
private def box18788_3_gram6_left : Option (Grid 12) := box18788_3_gram6_leftRows.map Grid.ofRows
private theorem box18788_3_gram6_left_eq : splitChild? row18788Orientation.signs box18788_3_gram6_run0 0 0 3 4 (98573160207450) false = box18788_3_gram6_left := by decide +kernel

private def box18788_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18788Orientation.signs box18788_3_gram6_run0 0 0 3 4 (98573160207450) true).map Grid.toRows)
private def box18788_3_gram6_right : Option (Grid 12) := box18788_3_gram6_rightRows.map Grid.ofRows
private theorem box18788_3_gram6_right_eq : splitChild? row18788Orientation.signs box18788_3_gram6_run0 0 0 3 4 (98573160207450) true = box18788_3_gram6_right := by decide +kernel

private def box18788_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram6_left.bind (run row18788Orientation.signs 28 0x21602130321021a461846084a18342636453a243a34265326032803140313240632081954385918460844263645342538543814353414031))).map Grid.toRows)
private def box18788_3_gram7_run0 : Option (Grid 12) := box18788_3_gram7_run0Rows.map Grid.ofRows
private theorem box18788_3_gram7_run0_eq : (box18788_3_gram6_left.bind (run row18788Orientation.signs 28 0x21602130321021a461846084a18342636453a243a34265326032803140313240632081954385918460844263645342538543814353414031)) = box18788_3_gram7_run0 := by decide +kernel

private theorem box18788_3_gram7_run : box18788_3_gram6_left.bind (run row18788Orientation.signs 28 0x21602130321021a461846084a18342636453a243a34265326032803140313240632081954385918460844263645342538543814353414031) = box18788_3_gram7_run0 :=
  box18788_3_gram7_run0_eq

def box18788_3_gram7 : Tree 12 := .close 28 0x21602130321021a461846084a18342636453a243a34265326032803140313240632081954385918460844263645342538543814353414031
private theorem box18788_3_gram7_checked : box18788_3_gram7.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box18788_3_gram7_run (by decide +kernel)

private def box18788_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram6_right.bind (run row18788Orientation.signs 17 0x64323261423163214321426021303210618460844263425321538143534164314031))).map Grid.toRows)
private def box18788_3_gram8_run0 : Option (Grid 12) := box18788_3_gram8_run0Rows.map Grid.ofRows
private theorem box18788_3_gram8_run0_eq : (box18788_3_gram6_right.bind (run row18788Orientation.signs 17 0x64323261423163214321426021303210618460844263425321538143534164314031)) = box18788_3_gram8_run0 := by decide +kernel

private theorem box18788_3_gram8_run : box18788_3_gram6_right.bind (run row18788Orientation.signs 17 0x64323261423163214321426021303210618460844263425321538143534164314031) = box18788_3_gram8_run0 :=
  box18788_3_gram8_run0_eq

def box18788_3_gram8 : Tree 12 := .close 17 0x64323261423163214321426021303210618460844263425321538143534164314031
private theorem box18788_3_gram8_checked : box18788_3_gram8.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box18788_3_gram8_run (by decide +kernel)

def box18788_3_gram6 : Tree 12 := .split 7 0x9840908590518540618464534051 3 4 (98573160207450) box18788_3_gram7 box18788_3_gram8
private theorem box18788_3_gram6_checked : box18788_3_gram6.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box18788_3_gram6_run box18788_3_gram6_left_eq box18788_3_gram6_right_eq box18788_3_gram7_checked box18788_3_gram8_checked

private def box18788_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram5_right.bind (run row18788Orientation.signs 11 0x54323251534142312130321042a54385548321535341))).map Grid.toRows)
private def box18788_3_gram9_run0 : Option (Grid 12) := box18788_3_gram9_run0Rows.map Grid.ofRows
private theorem box18788_3_gram9_run0_eq : (box18788_3_gram5_right.bind (run row18788Orientation.signs 11 0x54323251534142312130321042a54385548321535341)) = box18788_3_gram9_run0 := by decide +kernel

private theorem box18788_3_gram9_run : box18788_3_gram5_right.bind (run row18788Orientation.signs 11 0x54323251534142312130321042a54385548321535341) = box18788_3_gram9_run0 :=
  box18788_3_gram9_run0_eq

def box18788_3_gram9 : Tree 12 := .close 11 0x54323251534142312130321042a54385548321535341
private theorem box18788_3_gram9_checked : box18788_3_gram9.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box18788_3_gram9_run (by decide +kernel)

def box18788_3_gram5 : Tree 12 := .split 2 0x98539341 4 5 (155302218511552) box18788_3_gram6 box18788_3_gram9
private theorem box18788_3_gram5_checked : box18788_3_gram5.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box18788_3_gram5_run box18788_3_gram5_left_eq box18788_3_gram5_right_eq box18788_3_gram6_checked box18788_3_gram9_checked

private def box18788_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram4_right.bind (run row18788Orientation.signs 32 0x421042868254829340629342604264324051423150319321502121304310321060849154425321535432913240515341643161848143934254329341643142314031))).map Grid.toRows)
private def box18788_3_gram10_run0 : Option (Grid 12) := box18788_3_gram10_run0Rows.map Grid.ofRows
private theorem box18788_3_gram10_run0_eq : (box18788_3_gram4_right.bind (run row18788Orientation.signs 32 0x421042868254829340629342604264324051423150319321502121304310321060849154425321535432913240515341643161848143934254329341643142314031)) = box18788_3_gram10_run0 := by decide +kernel

private def box18788_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18788_3_gram10_run0.bind (run row18788Orientation.signs 1 0x4210))).map Grid.toRows)
private def box18788_3_gram10_run32 : Option (Grid 12) := box18788_3_gram10_run32Rows.map Grid.ofRows
private theorem box18788_3_gram10_run32_eq : (box18788_3_gram10_run0.bind (run row18788Orientation.signs 1 0x4210)) = box18788_3_gram10_run32 := by decide +kernel

private theorem box18788_3_gram10_run : box18788_3_gram4_right.bind (run row18788Orientation.signs 33 0x421042868254829340629342604264324051423150319321502121304310321060849154425321535432913240515341643161848143934254329341643142314031) = box18788_3_gram10_run32 :=
  run_from_eq row18788Orientation.signs 32 1 0x421042868254829340629342604264324051423150319321502121304310321060849154425321535432913240515341643161848143934254329341643142314031 box18788_3_gram10_run0_eq (box18788_3_gram10_run32_eq)

def box18788_3_gram10 : Tree 12 := .close 33 0x421042868254829340629342604264324051423150319321502121304310321060849154425321535432913240515341643161848143934254329341643142314031
private theorem box18788_3_gram10_checked : box18788_3_gram10.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box18788_3_gram10_run (by decide +kernel)

def box18788_3_gram4 : Tree 12 := .split 21 0x816391526132502121303210215321303210425321536032213032102153213032104385215321304210 3 4 (134137315727048) box18788_3_gram5 box18788_3_gram10
private theorem box18788_3_gram4_checked : box18788_3_gram4.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18788_3_gram4_run box18788_3_gram4_left_eq box18788_3_gram4_right_eq box18788_3_gram5_checked box18788_3_gram10_checked

def box18788_3_gram0 : Tree 12 := .split 10 0x6152653232102153213032106153215321303210 4 5 (113378073571005) box18788_3_gram1 box18788_3_gram4
private theorem box18788_3_gram0_checked : box18788_3_gram0.checkToFrom row18788Orientation.signs (fun _ => false) box18788_3_start = true :=
  Tree.checkToFrom_split_eq box18788_3_gram0_run box18788_3_gram0_left_eq box18788_3_gram0_right_eq box18788_3_gram1_checked box18788_3_gram4_checked

def box18788_3 : CoherenceTree 12 := .box box18788_3_gram0

theorem box18788_3_checked : box18788_3.withAngles row18788Pattern row18788Orientation.signs row18788Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18788Pattern) (s := row18788Orientation.signs) (cuts := row18788Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18788_3_gram0)
    box18788_3_start_eq box18788_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
