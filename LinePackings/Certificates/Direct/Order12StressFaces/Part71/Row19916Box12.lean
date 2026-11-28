module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box19916_12_start : Option (Grid 12) := box19916_12_startRows.map Grid.ofRows
private theorem box19916_12_start_eq : (some (angleStart row19916Pattern row19916Cuts (208221114021707, 208590549928640))) = box19916_12_start := by decide +kernel

private def box19916_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_start.bind (run row19916Orientation.signs 7 0xb175876381532153326021303210))).map Grid.toRows)
private def box19916_12_gram0_run0 : Option (Grid 12) := box19916_12_gram0_run0Rows.map Grid.ofRows
private theorem box19916_12_gram0_run0_eq : (box19916_12_start.bind (run row19916Orientation.signs 7 0xb175876381532153326021303210)) = box19916_12_gram0_run0 := by decide +kernel

private theorem box19916_12_gram0_run : box19916_12_start.bind (run row19916Orientation.signs 7 0xb175876381532153326021303210) = box19916_12_gram0_run0 :=
  box19916_12_gram0_run0_eq

private def box19916_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram0_run0 0 0 1 9 (117589355706549) false).map Grid.toRows)
private def box19916_12_gram0_left : Option (Grid 12) := box19916_12_gram0_leftRows.map Grid.ofRows
private theorem box19916_12_gram0_left_eq : splitChild? row19916Orientation.signs box19916_12_gram0_run0 0 0 1 9 (117589355706549) false = box19916_12_gram0_left := by decide +kernel

private def box19916_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram0_run0 0 0 1 9 (117589355706549) true).map Grid.toRows)
private def box19916_12_gram0_right : Option (Grid 12) := box19916_12_gram0_rightRows.map Grid.ofRows
private theorem box19916_12_gram0_right_eq : splitChild? row19916Orientation.signs box19916_12_gram0_run0 0 0 1 9 (117589355706549) true = box19916_12_gram0_right := by decide +kernel

private def box19916_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210))).map Grid.toRows)
private def box19916_12_gram1_run0 : Option (Grid 12) := box19916_12_gram1_run0Rows.map Grid.ofRows
private theorem box19916_12_gram1_run0_eq : (box19916_12_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210)) = box19916_12_gram1_run0 := by decide +kernel

private theorem box19916_12_gram1_run : box19916_12_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210) = box19916_12_gram1_run0 :=
  box19916_12_gram1_run0_eq

def box19916_12_gram1 : Tree 12 := .close 6 0x21b921b5b192b29121303210
private theorem box19916_12_gram1_checked : box19916_12_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_12_gram1_run (by decide +kernel)

private def box19916_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram0_right.bind (run row19916Orientation.signs 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_12_gram2_run0 : Option (Grid 12) := box19916_12_gram2_run0Rows.map Grid.ofRows
private theorem box19916_12_gram2_run0_eq : (box19916_12_gram0_right.bind (run row19916Orientation.signs 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210)) = box19916_12_gram2_run0 := by decide +kernel

private theorem box19916_12_gram2_run : box19916_12_gram0_right.bind (run row19916Orientation.signs 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210) = box19916_12_gram2_run0 :=
  box19916_12_gram2_run0_eq

private def box19916_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram2_run0 0 0 1 8 (117166467163331) false).map Grid.toRows)
private def box19916_12_gram2_left : Option (Grid 12) := box19916_12_gram2_leftRows.map Grid.ofRows
private theorem box19916_12_gram2_left_eq : splitChild? row19916Orientation.signs box19916_12_gram2_run0 0 0 1 8 (117166467163331) false = box19916_12_gram2_left := by decide +kernel

private def box19916_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram2_run0 0 0 1 8 (117166467163331) true).map Grid.toRows)
private def box19916_12_gram2_right : Option (Grid 12) := box19916_12_gram2_rightRows.map Grid.ofRows
private theorem box19916_12_gram2_right_eq : splitChild? row19916Orientation.signs box19916_12_gram2_run0 0 0 1 8 (117166467163331) true = box19916_12_gram2_right := by decide +kernel

private theorem box19916_12_gram3_run : box19916_12_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_12_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_12_gram2_left

private def box19916_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram2_left 0 0 1 9 (163089952817594) false).map Grid.toRows)
private def box19916_12_gram3_left : Option (Grid 12) := box19916_12_gram3_leftRows.map Grid.ofRows
private theorem box19916_12_gram3_left_eq : splitChild? row19916Orientation.signs box19916_12_gram2_left 0 0 1 9 (163089952817594) false = box19916_12_gram3_left := by decide +kernel

private def box19916_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram2_left 0 0 1 9 (163089952817594) true).map Grid.toRows)
private def box19916_12_gram3_right : Option (Grid 12) := box19916_12_gram3_rightRows.map Grid.ofRows
private theorem box19916_12_gram3_right_eq : splitChild? row19916Orientation.signs box19916_12_gram2_left 0 0 1 9 (163089952817594) true = box19916_12_gram3_right := by decide +kernel

private def box19916_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram3_left.bind (run row19916Orientation.signs 8 0x31202163326161206031612060316198))).map Grid.toRows)
private def box19916_12_gram4_run0 : Option (Grid 12) := box19916_12_gram4_run0Rows.map Grid.ofRows
private theorem box19916_12_gram4_run0_eq : (box19916_12_gram3_left.bind (run row19916Orientation.signs 8 0x31202163326161206031612060316198)) = box19916_12_gram4_run0 := by decide +kernel

private theorem box19916_12_gram4_run : box19916_12_gram3_left.bind (run row19916Orientation.signs 8 0x31202163326161206031612060316198) = box19916_12_gram4_run0 :=
  box19916_12_gram4_run0_eq

def box19916_12_gram4 : Tree 12 := .close 8 0x31202163326161206031612060316198
private theorem box19916_12_gram4_checked : box19916_12_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_12_gram4_run (by decide +kernel)

private def box19916_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram3_right.bind (run row19916Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box19916_12_gram5_run0 : Option (Grid 12) := box19916_12_gram5_run0Rows.map Grid.ofRows
private theorem box19916_12_gram5_run0_eq : (box19916_12_gram3_right.bind (run row19916Orientation.signs 2 0x90319381)) = box19916_12_gram5_run0 := by decide +kernel

private theorem box19916_12_gram5_run : box19916_12_gram3_right.bind (run row19916Orientation.signs 2 0x90319381) = box19916_12_gram5_run0 :=
  box19916_12_gram5_run0_eq

private def box19916_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram5_run0 0 0 1 8 (73909542334549) false).map Grid.toRows)
private def box19916_12_gram5_left : Option (Grid 12) := box19916_12_gram5_leftRows.map Grid.ofRows
private theorem box19916_12_gram5_left_eq : splitChild? row19916Orientation.signs box19916_12_gram5_run0 0 0 1 8 (73909542334549) false = box19916_12_gram5_left := by decide +kernel

private def box19916_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram5_run0 0 0 1 8 (73909542334549) true).map Grid.toRows)
private def box19916_12_gram5_right : Option (Grid 12) := box19916_12_gram5_rightRows.map Grid.ofRows
private theorem box19916_12_gram5_right_eq : splitChild? row19916Orientation.signs box19916_12_gram5_run0 0 0 1 8 (73909542334549) true = box19916_12_gram5_right := by decide +kernel

private def box19916_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram5_left.bind (run row19916Orientation.signs 26 0x32a1a381a261326121306120a184a26321536032a381326160318490612063986098849664a3a183618380739381908170818731))).map Grid.toRows)
private def box19916_12_gram6_run0 : Option (Grid 12) := box19916_12_gram6_run0Rows.map Grid.ofRows
private theorem box19916_12_gram6_run0_eq : (box19916_12_gram5_left.bind (run row19916Orientation.signs 26 0x32a1a381a261326121306120a184a26321536032a381326160318490612063986098849664a3a183618380739381908170818731)) = box19916_12_gram6_run0 := by decide +kernel

private theorem box19916_12_gram6_run : box19916_12_gram5_left.bind (run row19916Orientation.signs 26 0x32a1a381a261326121306120a184a26321536032a381326160318490612063986098849664a3a183618380739381908170818731) = box19916_12_gram6_run0 :=
  box19916_12_gram6_run0_eq

def box19916_12_gram6 : Tree 12 := .close 26 0x32a1a381a261326121306120a184a26321536032a381326160318490612063986098849664a3a183618380739381908170818731
private theorem box19916_12_gram6_checked : box19916_12_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_12_gram6_run (by decide +kernel)

private def box19916_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram5_right.bind (run row19916Orientation.signs 18 0x816361326321213032102163613221303210216332102163612060316120619860988031))).map Grid.toRows)
private def box19916_12_gram7_run0 : Option (Grid 12) := box19916_12_gram7_run0Rows.map Grid.ofRows
private theorem box19916_12_gram7_run0_eq : (box19916_12_gram5_right.bind (run row19916Orientation.signs 18 0x816361326321213032102163613221303210216332102163612060316120619860988031)) = box19916_12_gram7_run0 := by decide +kernel

private theorem box19916_12_gram7_run : box19916_12_gram5_right.bind (run row19916Orientation.signs 18 0x816361326321213032102163613221303210216332102163612060316120619860988031) = box19916_12_gram7_run0 :=
  box19916_12_gram7_run0_eq

def box19916_12_gram7 : Tree 12 := .close 18 0x816361326321213032102163613221303210216332102163612060316120619860988031
private theorem box19916_12_gram7_checked : box19916_12_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box19916_12_gram7_run (by decide +kernel)

def box19916_12_gram5 : Tree 12 := .split 2 0x90319381 1 8 (73909542334549) box19916_12_gram6 box19916_12_gram7
private theorem box19916_12_gram5_checked : box19916_12_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_12_gram5_run box19916_12_gram5_left_eq box19916_12_gram5_right_eq box19916_12_gram6_checked box19916_12_gram7_checked

def box19916_12_gram3 : Tree 12 := .split 0 0x0 1 9 (163089952817594) box19916_12_gram4 box19916_12_gram5
private theorem box19916_12_gram3_checked : box19916_12_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_12_gram3_run box19916_12_gram3_left_eq box19916_12_gram3_right_eq box19916_12_gram4_checked box19916_12_gram5_checked

private theorem box19916_12_gram8_run : box19916_12_gram2_right.bind (run row19916Orientation.signs 0 0x0) = box19916_12_gram2_right :=
  run_from_zero row19916Orientation.signs 0 box19916_12_gram2_right

private def box19916_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram2_right 0 0 1 9 (163089952817594) false).map Grid.toRows)
private def box19916_12_gram8_left : Option (Grid 12) := box19916_12_gram8_leftRows.map Grid.ofRows
private theorem box19916_12_gram8_left_eq : splitChild? row19916Orientation.signs box19916_12_gram2_right 0 0 1 9 (163089952817594) false = box19916_12_gram8_left := by decide +kernel

private def box19916_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram2_right 0 0 1 9 (163089952817594) true).map Grid.toRows)
private def box19916_12_gram8_right : Option (Grid 12) := box19916_12_gram8_rightRows.map Grid.ofRows
private theorem box19916_12_gram8_right_eq : splitChild? row19916Orientation.signs box19916_12_gram2_right 0 0 1 9 (163089952817594) true = box19916_12_gram8_right := by decide +kernel

private def box19916_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram8_left.bind (run row19916Orientation.signs 32 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120321021b9619881b7b265718365326032b6813210619881b77183b19260316120b26595626532b681603165206120603161a8619881b7718387b181b9b198b192))).map Grid.toRows)
private def box19916_12_gram9_run0 : Option (Grid 12) := box19916_12_gram9_run0Rows.map Grid.ofRows
private theorem box19916_12_gram9_run0_eq : (box19916_12_gram8_left.bind (run row19916Orientation.signs 32 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120321021b9619881b7b265718365326032b6813210619881b77183b19260316120b26595626532b681603165206120603161a8619881b7718387b181b9b198b192)) = box19916_12_gram9_run0 := by decide +kernel

private def box19916_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram9_run0.bind (run row19916Orientation.signs 28 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120))).map Grid.toRows)
private def box19916_12_gram9_run32 : Option (Grid 12) := box19916_12_gram9_run32Rows.map Grid.ofRows
private theorem box19916_12_gram9_run32_eq : (box19916_12_gram9_run0.bind (run row19916Orientation.signs 28 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120)) = box19916_12_gram9_run32 := by decide +kernel

private theorem box19916_12_gram9_run : box19916_12_gram8_left.bind (run row19916Orientation.signs 60 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120321021b9619881b7b265718365326032b6813210619881b77183b19260316120b26595626532b681603165206120603161a8619881b7718387b181b9b198b192) = box19916_12_gram9_run32 :=
  run_from_eq row19916Orientation.signs 32 28 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120321021b9619881b7b265718365326032b6813210619881b77183b19260316120b26595626532b681603165206120603161a8619881b7718387b181b9b198b192 box19916_12_gram9_run0_eq (box19916_12_gram9_run32_eq)

def box19916_12_gram9 : Tree 12 := .close 60 0x81b78196918661b57183b1926532b291b681b6719231213061203210619881b79385b26571832163b1929532653260329381603121306120321021b9619881b7b265718365326032b6813210619881b77183b19260316120b26595626532b681603165206120603161a8619881b7718387b181b9b198b192
private theorem box19916_12_gram9_checked : box19916_12_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box19916_12_gram9_run (by decide +kernel)

private def box19916_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram8_right.bind (run row19916Orientation.signs 2 0x90319341))).map Grid.toRows)
private def box19916_12_gram10_run0 : Option (Grid 12) := box19916_12_gram10_run0Rows.map Grid.ofRows
private theorem box19916_12_gram10_run0_eq : (box19916_12_gram8_right.bind (run row19916Orientation.signs 2 0x90319341)) = box19916_12_gram10_run0 := by decide +kernel

private theorem box19916_12_gram10_run : box19916_12_gram8_right.bind (run row19916Orientation.signs 2 0x90319341) = box19916_12_gram10_run0 :=
  box19916_12_gram10_run0_eq

private def box19916_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram10_run0 0 0 1 8 (160423391992112) false).map Grid.toRows)
private def box19916_12_gram10_left : Option (Grid 12) := box19916_12_gram10_leftRows.map Grid.ofRows
private theorem box19916_12_gram10_left_eq : splitChild? row19916Orientation.signs box19916_12_gram10_run0 0 0 1 8 (160423391992112) false = box19916_12_gram10_left := by decide +kernel

private def box19916_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_12_gram10_run0 0 0 1 8 (160423391992112) true).map Grid.toRows)
private def box19916_12_gram10_right : Option (Grid 12) := box19916_12_gram10_rightRows.map Grid.ofRows
private theorem box19916_12_gram10_right_eq : splitChild? row19916Orientation.signs box19916_12_gram10_run0 0 0 1 8 (160423391992112) true = box19916_12_gram10_right := by decide +kernel

private def box19916_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram10_left.bind (run row19916Orientation.signs 32 0x98658563953265323261632121303210639893652163953265326132213032102163954161206098546365324381908190316520649861986098849193818031))).map Grid.toRows)
private def box19916_12_gram11_run0 : Option (Grid 12) := box19916_12_gram11_run0Rows.map Grid.ofRows
private theorem box19916_12_gram11_run0_eq : (box19916_12_gram10_left.bind (run row19916Orientation.signs 32 0x98658563953265323261632121303210639893652163953265326132213032102163954161206098546365324381908190316520649861986098849193818031)) = box19916_12_gram11_run0 := by decide +kernel

private theorem box19916_12_gram11_run : box19916_12_gram10_left.bind (run row19916Orientation.signs 32 0x98658563953265323261632121303210639893652163953265326132213032102163954161206098546365324381908190316520649861986098849193818031) = box19916_12_gram11_run0 :=
  box19916_12_gram11_run0_eq

def box19916_12_gram11 : Tree 12 := .close 32 0x98658563953265323261632121303210639893652163953265326132213032102163954161206098546365324381908190316520649861986098849193818031
private theorem box19916_12_gram11_checked : box19916_12_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box19916_12_gram11_run (by decide +kernel)

private def box19916_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_12_gram10_right.bind (run row19916Orientation.signs 10 0x61a4a194a964649861877683718387b184918431))).map Grid.toRows)
private def box19916_12_gram12_run0 : Option (Grid 12) := box19916_12_gram12_run0Rows.map Grid.ofRows
private theorem box19916_12_gram12_run0_eq : (box19916_12_gram10_right.bind (run row19916Orientation.signs 10 0x61a4a194a964649861877683718387b184918431)) = box19916_12_gram12_run0 := by decide +kernel

private theorem box19916_12_gram12_run : box19916_12_gram10_right.bind (run row19916Orientation.signs 10 0x61a4a194a964649861877683718387b184918431) = box19916_12_gram12_run0 :=
  box19916_12_gram12_run0_eq

def box19916_12_gram12 : Tree 12 := .close 10 0x61a4a194a964649861877683718387b184918431
private theorem box19916_12_gram12_checked : box19916_12_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box19916_12_gram12_run (by decide +kernel)

def box19916_12_gram10 : Tree 12 := .split 2 0x90319341 1 8 (160423391992112) box19916_12_gram11 box19916_12_gram12
private theorem box19916_12_gram10_checked : box19916_12_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box19916_12_gram10_run box19916_12_gram10_left_eq box19916_12_gram10_right_eq box19916_12_gram11_checked box19916_12_gram12_checked

def box19916_12_gram8 : Tree 12 := .split 0 0x0 1 9 (163089952817594) box19916_12_gram9 box19916_12_gram10
private theorem box19916_12_gram8_checked : box19916_12_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_12_gram8_run box19916_12_gram8_left_eq box19916_12_gram8_right_eq box19916_12_gram9_checked box19916_12_gram10_checked

def box19916_12_gram2 : Tree 12 := .split 20 0x61205021213032102153603221303210215321303210215321303210215321303210215321303210 1 8 (117166467163331) box19916_12_gram3 box19916_12_gram8
private theorem box19916_12_gram2_checked : box19916_12_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_12_gram2_run box19916_12_gram2_left_eq box19916_12_gram2_right_eq box19916_12_gram3_checked box19916_12_gram8_checked

def box19916_12_gram0 : Tree 12 := .split 7 0xb175876381532153326021303210 1 9 (117589355706549) box19916_12_gram1 box19916_12_gram2
private theorem box19916_12_gram0_checked : box19916_12_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_12_start = true :=
  Tree.checkToFrom_split_eq box19916_12_gram0_run box19916_12_gram0_left_eq box19916_12_gram0_right_eq box19916_12_gram1_checked box19916_12_gram2_checked

def box19916_12 : CoherenceTree 12 := .box box19916_12_gram0

theorem box19916_12_checked : box19916_12.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box19916_12_gram0)
    box19916_12_start_eq box19916_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
