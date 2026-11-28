module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box5091_3_start : Option (Grid 12) := box5091_3_startRows.map Grid.ofRows
private theorem box5091_3_start_eq : (some (angleStart row5091Pattern row5091Cuts (204896190859312, 205265626766245))) = box5091_3_start := by decide +kernel

private def box5091_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_start.bind (run row5091Orientation.signs 8 0x65b23261403121303210b5a9748351634381326121303210))).map Grid.toRows)
private def box5091_3_gram0_run0 : Option (Grid 12) := box5091_3_gram0_run0Rows.map Grid.ofRows
private theorem box5091_3_gram0_run0_eq : (box5091_3_start.bind (run row5091Orientation.signs 8 0x65b23261403121303210b5a9748351634381326121303210)) = box5091_3_gram0_run0 := by decide +kernel

private def box5091_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram0_run0.bind (run row5091Orientation.signs 4 0x65b2326140312130))).map Grid.toRows)
private def box5091_3_gram0_run8 : Option (Grid 12) := box5091_3_gram0_run8Rows.map Grid.ofRows
private theorem box5091_3_gram0_run8_eq : (box5091_3_gram0_run0.bind (run row5091Orientation.signs 4 0x65b2326140312130)) = box5091_3_gram0_run8 := by decide +kernel

private theorem box5091_3_gram0_run : box5091_3_start.bind (run row5091Orientation.signs 12 0x65b23261403121303210b5a9748351634381326121303210) = box5091_3_gram0_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x65b23261403121303210b5a9748351634381326121303210 box5091_3_gram0_run0_eq (box5091_3_gram0_run8_eq)

private def box5091_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram0_run8 0 0 5 6 (103760822277108) false).map Grid.toRows)
private def box5091_3_gram0_left : Option (Grid 12) := box5091_3_gram0_leftRows.map Grid.ofRows
private theorem box5091_3_gram0_left_eq : splitChild? row5091Orientation.signs box5091_3_gram0_run8 0 0 5 6 (103760822277108) false = box5091_3_gram0_left := by decide +kernel

private def box5091_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram0_run8 0 0 5 6 (103760822277108) true).map Grid.toRows)
private def box5091_3_gram0_right : Option (Grid 12) := box5091_3_gram0_rightRows.map Grid.ofRows
private theorem box5091_3_gram0_right_eq : splitChild? row5091Orientation.signs box5091_3_gram0_run8 0 0 5 6 (103760822277108) true = box5091_3_gram0_right := by decide +kernel

private def box5091_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram0_left.bind (run row5091Orientation.signs 8 0x76206032321021303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5091_3_gram1_run0 : Option (Grid 12) := box5091_3_gram1_run0Rows.map Grid.ofRows
private theorem box5091_3_gram1_run0_eq : (box5091_3_gram0_left.bind (run row5091Orientation.signs 8 0x76206032321021303210326121303210326121303210326121303210)) = box5091_3_gram1_run0 := by decide +kernel

private def box5091_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram1_run0.bind (run row5091Orientation.signs 6 0x762060323210213032103261))).map Grid.toRows)
private def box5091_3_gram1_run8 : Option (Grid 12) := box5091_3_gram1_run8Rows.map Grid.ofRows
private theorem box5091_3_gram1_run8_eq : (box5091_3_gram1_run0.bind (run row5091Orientation.signs 6 0x762060323210213032103261)) = box5091_3_gram1_run8 := by decide +kernel

private theorem box5091_3_gram1_run : box5091_3_gram0_left.bind (run row5091Orientation.signs 14 0x76206032321021303210326121303210326121303210326121303210) = box5091_3_gram1_run8 :=
  run_from_eq row5091Orientation.signs 8 6 0x76206032321021303210326121303210326121303210326121303210 box5091_3_gram1_run0_eq (box5091_3_gram1_run8_eq)

private def box5091_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram1_run8 0 0 6 7 (115350719103499) false).map Grid.toRows)
private def box5091_3_gram1_left : Option (Grid 12) := box5091_3_gram1_leftRows.map Grid.ofRows
private theorem box5091_3_gram1_left_eq : splitChild? row5091Orientation.signs box5091_3_gram1_run8 0 0 6 7 (115350719103499) false = box5091_3_gram1_left := by decide +kernel

private def box5091_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram1_run8 0 0 6 7 (115350719103499) true).map Grid.toRows)
private def box5091_3_gram1_right : Option (Grid 12) := box5091_3_gram1_rightRows.map Grid.ofRows
private theorem box5091_3_gram1_right_eq : splitChild? row5091Orientation.signs box5091_3_gram1_run8 0 0 6 7 (115350719103499) true = box5091_3_gram1_right := by decide +kernel

private def box5091_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram1_left.bind (run row5091Orientation.signs 8 0x617271322130321032b7b37676b3b372213032b7b376))).map Grid.toRows)
private def box5091_3_gram2_run0 : Option (Grid 12) := box5091_3_gram2_run0Rows.map Grid.ofRows
private theorem box5091_3_gram2_run0_eq : (box5091_3_gram1_left.bind (run row5091Orientation.signs 8 0x617271322130321032b7b37676b3b372213032b7b376)) = box5091_3_gram2_run0 := by decide +kernel

private def box5091_3_gram2_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram2_run0.bind (run row5091Orientation.signs 3 0x617271322130))).map Grid.toRows)
private def box5091_3_gram2_run8 : Option (Grid 12) := box5091_3_gram2_run8Rows.map Grid.ofRows
private theorem box5091_3_gram2_run8_eq : (box5091_3_gram2_run0.bind (run row5091Orientation.signs 3 0x617271322130)) = box5091_3_gram2_run8 := by decide +kernel

private theorem box5091_3_gram2_run : box5091_3_gram1_left.bind (run row5091Orientation.signs 11 0x617271322130321032b7b37676b3b372213032b7b376) = box5091_3_gram2_run8 :=
  run_from_eq row5091Orientation.signs 8 3 0x617271322130321032b7b37676b3b372213032b7b376 box5091_3_gram2_run0_eq (box5091_3_gram2_run8_eq)

def box5091_3_gram2 : Tree 12 := .close 11 0x617271322130321032b7b37676b3b372213032b7b376
private theorem box5091_3_gram2_checked : box5091_3_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box5091_3_gram2_run (by decide +kernel)

private def box5091_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram1_right.bind (run row5091Orientation.signs 2 0xb3a7a387))).map Grid.toRows)
private def box5091_3_gram3_run0 : Option (Grid 12) := box5091_3_gram3_run0Rows.map Grid.ofRows
private theorem box5091_3_gram3_run0_eq : (box5091_3_gram1_right.bind (run row5091Orientation.signs 2 0xb3a7a387)) = box5091_3_gram3_run0 := by decide +kernel

private theorem box5091_3_gram3_run : box5091_3_gram1_right.bind (run row5091Orientation.signs 2 0xb3a7a387) = box5091_3_gram3_run0 :=
  box5091_3_gram3_run0_eq

private def box5091_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram3_run0 0 0 5 6 (60294543716875) false).map Grid.toRows)
private def box5091_3_gram3_left : Option (Grid 12) := box5091_3_gram3_leftRows.map Grid.ofRows
private theorem box5091_3_gram3_left_eq : splitChild? row5091Orientation.signs box5091_3_gram3_run0 0 0 5 6 (60294543716875) false = box5091_3_gram3_left := by decide +kernel

private def box5091_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram3_run0 0 0 5 6 (60294543716875) true).map Grid.toRows)
private def box5091_3_gram3_right : Option (Grid 12) := box5091_3_gram3_rightRows.map Grid.ofRows
private theorem box5091_3_gram3_right_eq : splitChild? row5091Orientation.signs box5091_3_gram3_run0 0 0 5 6 (60294543716875) true = box5091_3_gram3_right := by decide +kernel

private def box5091_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram3_left.bind (run row5091Orientation.signs 8 0xb8324031438193b7b3728162b376827676a593655063))).map Grid.toRows)
private def box5091_3_gram4_run0 : Option (Grid 12) := box5091_3_gram4_run0Rows.map Grid.ofRows
private theorem box5091_3_gram4_run0_eq : (box5091_3_gram3_left.bind (run row5091Orientation.signs 8 0xb8324031438193b7b3728162b376827676a593655063)) = box5091_3_gram4_run0 := by decide +kernel

private def box5091_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram4_run0.bind (run row5091Orientation.signs 3 0xb83240314381))).map Grid.toRows)
private def box5091_3_gram4_run8 : Option (Grid 12) := box5091_3_gram4_run8Rows.map Grid.ofRows
private theorem box5091_3_gram4_run8_eq : (box5091_3_gram4_run0.bind (run row5091Orientation.signs 3 0xb83240314381)) = box5091_3_gram4_run8 := by decide +kernel

private theorem box5091_3_gram4_run : box5091_3_gram3_left.bind (run row5091Orientation.signs 11 0xb8324031438193b7b3728162b376827676a593655063) = box5091_3_gram4_run8 :=
  run_from_eq row5091Orientation.signs 8 3 0xb8324031438193b7b3728162b376827676a593655063 box5091_3_gram4_run0_eq (box5091_3_gram4_run8_eq)

private def box5091_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram4_run8 0 0 6 7 (145225988189640) false).map Grid.toRows)
private def box5091_3_gram4_left : Option (Grid 12) := box5091_3_gram4_leftRows.map Grid.ofRows
private theorem box5091_3_gram4_left_eq : splitChild? row5091Orientation.signs box5091_3_gram4_run8 0 0 6 7 (145225988189640) false = box5091_3_gram4_left := by decide +kernel

private def box5091_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram4_run8 0 0 6 7 (145225988189640) true).map Grid.toRows)
private def box5091_3_gram4_right : Option (Grid 12) := box5091_3_gram4_rightRows.map Grid.ofRows
private theorem box5091_3_gram4_right_eq : splitChild? row5091Orientation.signs box5091_3_gram4_run8 0 0 6 7 (145225988189640) true = box5091_3_gram4_right := by decide +kernel

private def box5091_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram4_left.bind (run row5091Orientation.signs 6 0xa052a2b3a38787b6b832b376))).map Grid.toRows)
private def box5091_3_gram5_run0 : Option (Grid 12) := box5091_3_gram5_run0Rows.map Grid.ofRows
private theorem box5091_3_gram5_run0_eq : (box5091_3_gram4_left.bind (run row5091Orientation.signs 6 0xa052a2b3a38787b6b832b376)) = box5091_3_gram5_run0 := by decide +kernel

private theorem box5091_3_gram5_run : box5091_3_gram4_left.bind (run row5091Orientation.signs 6 0xa052a2b3a38787b6b832b376) = box5091_3_gram5_run0 :=
  box5091_3_gram5_run0_eq

private def box5091_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram5_run0 0 0 5 6 (38561404436758) false).map Grid.toRows)
private def box5091_3_gram5_left : Option (Grid 12) := box5091_3_gram5_leftRows.map Grid.ofRows
private theorem box5091_3_gram5_left_eq : splitChild? row5091Orientation.signs box5091_3_gram5_run0 0 0 5 6 (38561404436758) false = box5091_3_gram5_left := by decide +kernel

private def box5091_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram5_run0 0 0 5 6 (38561404436758) true).map Grid.toRows)
private def box5091_3_gram5_right : Option (Grid 12) := box5091_3_gram5_rightRows.map Grid.ofRows
private theorem box5091_3_gram5_right_eq : splitChild? row5091Orientation.signs box5091_3_gram5_run0 0 0 5 6 (38561404436758) true = box5091_3_gram5_right := by decide +kernel

private def box5091_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram5_left.bind (run row5091Orientation.signs 1 0xb563))).map Grid.toRows)
private def box5091_3_gram6_run0 : Option (Grid 12) := box5091_3_gram6_run0Rows.map Grid.ofRows
private theorem box5091_3_gram6_run0_eq : (box5091_3_gram5_left.bind (run row5091Orientation.signs 1 0xb563)) = box5091_3_gram6_run0 := by decide +kernel

private theorem box5091_3_gram6_run : box5091_3_gram5_left.bind (run row5091Orientation.signs 1 0xb563) = box5091_3_gram6_run0 :=
  box5091_3_gram6_run0_eq

private def box5091_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram6_run0 0 0 6 7 (130288353646569) false).map Grid.toRows)
private def box5091_3_gram6_left : Option (Grid 12) := box5091_3_gram6_leftRows.map Grid.ofRows
private theorem box5091_3_gram6_left_eq : splitChild? row5091Orientation.signs box5091_3_gram6_run0 0 0 6 7 (130288353646569) false = box5091_3_gram6_left := by decide +kernel

private def box5091_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_3_gram6_run0 0 0 6 7 (130288353646569) true).map Grid.toRows)
private def box5091_3_gram6_right : Option (Grid 12) := box5091_3_gram6_rightRows.map Grid.ofRows
private theorem box5091_3_gram6_right_eq : splitChild? row5091Orientation.signs box5091_3_gram6_run0 0 0 6 7 (130288353646569) true = box5091_3_gram6_right := by decide +kernel

private def box5091_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram6_left.bind (run row5091Orientation.signs 8 0x605260325032321053b732767263213032b7b576b376))).map Grid.toRows)
private def box5091_3_gram7_run0 : Option (Grid 12) := box5091_3_gram7_run0Rows.map Grid.ofRows
private theorem box5091_3_gram7_run0_eq : (box5091_3_gram6_left.bind (run row5091Orientation.signs 8 0x605260325032321053b732767263213032b7b576b376)) = box5091_3_gram7_run0 := by decide +kernel

private def box5091_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram7_run0.bind (run row5091Orientation.signs 3 0x605260325032))).map Grid.toRows)
private def box5091_3_gram7_run8 : Option (Grid 12) := box5091_3_gram7_run8Rows.map Grid.ofRows
private theorem box5091_3_gram7_run8_eq : (box5091_3_gram7_run0.bind (run row5091Orientation.signs 3 0x605260325032)) = box5091_3_gram7_run8 := by decide +kernel

private theorem box5091_3_gram7_run : box5091_3_gram6_left.bind (run row5091Orientation.signs 11 0x605260325032321053b732767263213032b7b576b376) = box5091_3_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 3 0x605260325032321053b732767263213032b7b576b376 box5091_3_gram7_run0_eq (box5091_3_gram7_run8_eq)

def box5091_3_gram7 : Tree 12 := .close 11 0x605260325032321053b732767263213032b7b576b376
private theorem box5091_3_gram7_checked : box5091_3_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box5091_3_gram7_run (by decide +kernel)

private def box5091_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram6_right.bind (run row5091Orientation.signs 8 0xa375a3655362321053b7a38787b6b832213032b6b286b876b576b3768276a675))).map Grid.toRows)
private def box5091_3_gram8_run0 : Option (Grid 12) := box5091_3_gram8_run0Rows.map Grid.ofRows
private theorem box5091_3_gram8_run0_eq : (box5091_3_gram6_right.bind (run row5091Orientation.signs 8 0xa375a3655362321053b7a38787b6b832213032b6b286b876b576b3768276a675)) = box5091_3_gram8_run0 := by decide +kernel

private def box5091_3_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram8_run0.bind (run row5091Orientation.signs 8 0xa375a3655362321053b7a38787b6b832))).map Grid.toRows)
private def box5091_3_gram8_run8 : Option (Grid 12) := box5091_3_gram8_run8Rows.map Grid.ofRows
private theorem box5091_3_gram8_run8_eq : (box5091_3_gram8_run0.bind (run row5091Orientation.signs 8 0xa375a3655362321053b7a38787b6b832)) = box5091_3_gram8_run8 := by decide +kernel

private theorem box5091_3_gram8_run : box5091_3_gram6_right.bind (run row5091Orientation.signs 16 0xa375a3655362321053b7a38787b6b832213032b6b286b876b576b3768276a675) = box5091_3_gram8_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0xa375a3655362321053b7a38787b6b832213032b6b286b876b576b3768276a675 box5091_3_gram8_run0_eq (box5091_3_gram8_run8_eq)

def box5091_3_gram8 : Tree 12 := .close 16 0xa375a3655362321053b7a38787b6b832213032b6b286b876b576b3768276a675
private theorem box5091_3_gram8_checked : box5091_3_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box5091_3_gram8_run (by decide +kernel)

def box5091_3_gram6 : Tree 12 := .split 1 0xb563 6 7 (130288353646569) box5091_3_gram7 box5091_3_gram8
private theorem box5091_3_gram6_checked : box5091_3_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box5091_3_gram6_run box5091_3_gram6_left_eq box5091_3_gram6_right_eq box5091_3_gram7_checked box5091_3_gram8_checked

private def box5091_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram5_right.bind (run row5091Orientation.signs 6 0xa075a0737063506350626052))).map Grid.toRows)
private def box5091_3_gram9_run0 : Option (Grid 12) := box5091_3_gram9_run0Rows.map Grid.ofRows
private theorem box5091_3_gram9_run0_eq : (box5091_3_gram5_right.bind (run row5091Orientation.signs 6 0xa075a0737063506350626052)) = box5091_3_gram9_run0 := by decide +kernel

private theorem box5091_3_gram9_run : box5091_3_gram5_right.bind (run row5091Orientation.signs 6 0xa075a0737063506350626052) = box5091_3_gram9_run0 :=
  box5091_3_gram9_run0_eq

def box5091_3_gram9 : Tree 12 := .close 6 0xa075a0737063506350626052
private theorem box5091_3_gram9_checked : box5091_3_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box5091_3_gram9_run (by decide +kernel)

def box5091_3_gram5 : Tree 12 := .split 6 0xa052a2b3a38787b6b832b376 5 6 (38561404436758) box5091_3_gram6 box5091_3_gram9
private theorem box5091_3_gram5_checked : box5091_3_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_3_gram5_run box5091_3_gram5_left_eq box5091_3_gram5_right_eq box5091_3_gram6_checked box5091_3_gram9_checked

private def box5091_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram4_right.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286b8768576b3768276a675976574657063))).map Grid.toRows)
private def box5091_3_gram10_run0 : Option (Grid 12) := box5091_3_gram10_run0Rows.map Grid.ofRows
private theorem box5091_3_gram10_run0_eq : (box5091_3_gram4_right.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286b8768576b3768276a675976574657063)) = box5091_3_gram10_run0 := by decide +kernel

private def box5091_3_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram10_run0.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286))).map Grid.toRows)
private def box5091_3_gram10_run8 : Option (Grid 12) := box5091_3_gram10_run8Rows.map Grid.ofRows
private theorem box5091_3_gram10_run8_eq : (box5091_3_gram10_run0.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286)) = box5091_3_gram10_run8 := by decide +kernel

private def box5091_3_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram10_run8.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a48398538532))).map Grid.toRows)
private def box5091_3_gram10_run16 : Option (Grid 12) := box5091_3_gram10_run16Rows.map Grid.ofRows
private theorem box5091_3_gram10_run16_eq : (box5091_3_gram10_run8.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a48398538532)) = box5091_3_gram10_run16 := by decide +kernel

private def box5091_3_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram10_run16.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387))).map Grid.toRows)
private def box5091_3_gram10_run24 : Option (Grid 12) := box5091_3_gram10_run24Rows.map Grid.ofRows
private theorem box5091_3_gram10_run24_eq : (box5091_3_gram10_run16.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387)) = box5091_3_gram10_run24 := by decide +kernel

private def box5091_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram10_run24.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031))).map Grid.toRows)
private def box5091_3_gram10_run32 : Option (Grid 12) := box5091_3_gram10_run32Rows.map Grid.ofRows
private theorem box5091_3_gram10_run32_eq : (box5091_3_gram10_run24.bind (run row5091Orientation.signs 8 0x4087749597855493978374835483708398438372807280628732853260324031)) = box5091_3_gram10_run32 := by decide +kernel

private def box5091_3_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram10_run32.bind (run row5091Orientation.signs 8 0x40877495978554939783748354837083))).map Grid.toRows)
private def box5091_3_gram10_run40 : Option (Grid 12) := box5091_3_gram10_run40Rows.map Grid.ofRows
private theorem box5091_3_gram10_run40_eq : (box5091_3_gram10_run32.bind (run row5091Orientation.signs 8 0x40877495978554939783748354837083)) = box5091_3_gram10_run40 := by decide +kernel

private theorem box5091_3_gram10_run : box5091_3_gram4_right.bind (run row5091Orientation.signs 48 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286b8768576b3768276a675976574657063) = box5091_3_gram10_run40 :=
  run_from_eq row5091Orientation.signs 8 40 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286b8768576b3768276a675976574657063 box5091_3_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 32 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286 box5091_3_gram10_run8_eq (run_from_eq row5091Orientation.signs 8 24 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a48398538532 box5091_3_gram10_run16_eq (run_from_eq row5091Orientation.signs 8 16 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387 box5091_3_gram10_run24_eq (run_from_eq row5091Orientation.signs 8 8 0x4087749597855493978374835483708398438372807280628732853260324031 box5091_3_gram10_run32_eq (box5091_3_gram10_run40_eq)))))

def box5091_3_gram10 : Tree 12 := .close 48 0x4087749597855493978374835483708398438372807280628732853260324031432142702130321093ba42a853a7a387328787a572a5a265a2b3a483985385322130a3b785a7a387428787b632b6b286b8768576b3768276a675976574657063
private theorem box5091_3_gram10_checked : box5091_3_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box5091_3_gram10_run (by decide +kernel)

def box5091_3_gram4 : Tree 12 := .split 11 0xb8324031438193b7b3728162b376827676a593655063 6 7 (145225988189640) box5091_3_gram5 box5091_3_gram10
private theorem box5091_3_gram4_checked : box5091_3_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box5091_3_gram4_run box5091_3_gram4_left_eq box5091_3_gram4_right_eq box5091_3_gram5_checked box5091_3_gram10_checked

private def box5091_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram3_right.bind (run row5091Orientation.signs 8 0x60b7b0a7b07676a5a075a0735073b0637063765360535062))).map Grid.toRows)
private def box5091_3_gram11_run0 : Option (Grid 12) := box5091_3_gram11_run0Rows.map Grid.ofRows
private theorem box5091_3_gram11_run0_eq : (box5091_3_gram3_right.bind (run row5091Orientation.signs 8 0x60b7b0a7b07676a5a075a0735073b0637063765360535062)) = box5091_3_gram11_run0 := by decide +kernel

private def box5091_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram11_run0.bind (run row5091Orientation.signs 4 0x60b7b0a7b07676a5))).map Grid.toRows)
private def box5091_3_gram11_run8 : Option (Grid 12) := box5091_3_gram11_run8Rows.map Grid.ofRows
private theorem box5091_3_gram11_run8_eq : (box5091_3_gram11_run0.bind (run row5091Orientation.signs 4 0x60b7b0a7b07676a5)) = box5091_3_gram11_run8 := by decide +kernel

private theorem box5091_3_gram11_run : box5091_3_gram3_right.bind (run row5091Orientation.signs 12 0x60b7b0a7b07676a5a075a0735073b0637063765360535062) = box5091_3_gram11_run8 :=
  run_from_eq row5091Orientation.signs 8 4 0x60b7b0a7b07676a5a075a0735073b0637063765360535062 box5091_3_gram11_run0_eq (box5091_3_gram11_run8_eq)

def box5091_3_gram11 : Tree 12 := .close 12 0x60b7b0a7b07676a5a075a0735073b0637063765360535062
private theorem box5091_3_gram11_checked : box5091_3_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box5091_3_gram11_run (by decide +kernel)

def box5091_3_gram3 : Tree 12 := .split 2 0xb3a7a387 5 6 (60294543716875) box5091_3_gram4 box5091_3_gram11
private theorem box5091_3_gram3_checked : box5091_3_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box5091_3_gram3_run box5091_3_gram3_left_eq box5091_3_gram3_right_eq box5091_3_gram4_checked box5091_3_gram11_checked

def box5091_3_gram1 : Tree 12 := .split 14 0x76206032321021303210326121303210326121303210326121303210 6 7 (115350719103499) box5091_3_gram2 box5091_3_gram3
private theorem box5091_3_gram1_checked : box5091_3_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_3_gram1_run box5091_3_gram1_left_eq box5091_3_gram1_right_eq box5091_3_gram2_checked box5091_3_gram3_checked

private def box5091_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram0_right.bind (run row5091Orientation.signs 8 0x2041423140314350425021305410321032b7b36551625062603221303210))).map Grid.toRows)
private def box5091_3_gram12_run0 : Option (Grid 12) := box5091_3_gram12_run0Rows.map Grid.ofRows
private theorem box5091_3_gram12_run0_eq : (box5091_3_gram0_right.bind (run row5091Orientation.signs 8 0x2041423140314350425021305410321032b7b36551625062603221303210)) = box5091_3_gram12_run0 := by decide +kernel

private def box5091_3_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_3_gram12_run0.bind (run row5091Orientation.signs 7 0x2041423140314350425021305410))).map Grid.toRows)
private def box5091_3_gram12_run8 : Option (Grid 12) := box5091_3_gram12_run8Rows.map Grid.ofRows
private theorem box5091_3_gram12_run8_eq : (box5091_3_gram12_run0.bind (run row5091Orientation.signs 7 0x2041423140314350425021305410)) = box5091_3_gram12_run8 := by decide +kernel

private theorem box5091_3_gram12_run : box5091_3_gram0_right.bind (run row5091Orientation.signs 15 0x2041423140314350425021305410321032b7b36551625062603221303210) = box5091_3_gram12_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0x2041423140314350425021305410321032b7b36551625062603221303210 box5091_3_gram12_run0_eq (box5091_3_gram12_run8_eq)

def box5091_3_gram12 : Tree 12 := .close 15 0x2041423140314350425021305410321032b7b36551625062603221303210
private theorem box5091_3_gram12_checked : box5091_3_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box5091_3_gram12_run (by decide +kernel)

def box5091_3_gram0 : Tree 12 := .split 12 0x65b23261403121303210b5a9748351634381326121303210 5 6 (103760822277108) box5091_3_gram1 box5091_3_gram12
private theorem box5091_3_gram0_checked : box5091_3_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_3_start = true :=
  Tree.checkToFrom_split_eq box5091_3_gram0_run box5091_3_gram0_left_eq box5091_3_gram0_right_eq box5091_3_gram1_checked box5091_3_gram12_checked

def box5091_3 : CoherenceTree 12 := .box box5091_3_gram0

theorem box5091_3_checked : box5091_3.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box5091_3_gram0)
    box5091_3_start_eq box5091_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
