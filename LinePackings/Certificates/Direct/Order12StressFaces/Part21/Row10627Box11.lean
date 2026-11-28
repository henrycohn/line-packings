module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box10627_11_start : Option (Grid 12) := box10627_11_startRows.map Grid.ofRows
private theorem box10627_11_start_eq : (some (angleStart row10627Pattern row10627Cuts (208590549928640, 208959985835573))) = box10627_11_start := by decide +kernel

private def box10627_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_start.bind (run row10627Orientation.signs 14 0xa052605221303210a2b5ba85506260525062605221303210a0835062))).map Grid.toRows)
private def box10627_11_gram0_run0 : Option (Grid 12) := box10627_11_gram0_run0Rows.map Grid.ofRows
private theorem box10627_11_gram0_run0_eq : (box10627_11_start.bind (run row10627Orientation.signs 14 0xa052605221303210a2b5ba85506260525062605221303210a0835062)) = box10627_11_gram0_run0 := by decide +kernel

private theorem box10627_11_gram0_run : box10627_11_start.bind (run row10627Orientation.signs 14 0xa052605221303210a2b5ba85506260525062605221303210a0835062) = box10627_11_gram0_run0 :=
  box10627_11_gram0_run0_eq

private def box10627_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram0_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
private def box10627_11_gram0_left : Option (Grid 12) := box10627_11_gram0_leftRows.map Grid.ofRows
private theorem box10627_11_gram0_left_eq : splitChild? row10627Orientation.signs box10627_11_gram0_run0 0 0 4 6 (-118321138968951) false = box10627_11_gram0_left := by decide +kernel

private def box10627_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram0_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
private def box10627_11_gram0_right : Option (Grid 12) := box10627_11_gram0_rightRows.map Grid.ofRows
private theorem box10627_11_gram0_right_eq : splitChild? row10627Orientation.signs box10627_11_gram0_run0 0 0 4 6 (-118321138968951) true = box10627_11_gram0_right := by decide +kernel

private def box10627_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram0_left.bind (run row10627Orientation.signs 32 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5a2b582b5ba855062a05260524031438060a885b686b5a2b5ba855062a0524031438060a885b686b5a2b5ba85a05285b686b5a2b5ba85437185b654b674a686a4))).map Grid.toRows)
private def box10627_11_gram1_run0 : Option (Grid 12) := box10627_11_gram1_run0Rows.map Grid.ofRows
private theorem box10627_11_gram1_run0_eq : (box10627_11_gram0_left.bind (run row10627Orientation.signs 32 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5a2b582b5ba855062a05260524031438060a885b686b5a2b5ba855062a0524031438060a885b686b5a2b5ba85a05285b686b5a2b5ba85437185b654b674a686a4)) = box10627_11_gram1_run0 := by decide +kernel

private def box10627_11_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram1_run0.bind (run row10627Orientation.signs 32 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5))).map Grid.toRows)
private def box10627_11_gram1_run32 : Option (Grid 12) := box10627_11_gram1_run32Rows.map Grid.ofRows
private theorem box10627_11_gram1_run32_eq : (box10627_11_gram1_run0.bind (run row10627Orientation.signs 32 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5)) = box10627_11_gram1_run32 := by decide +kernel

private def box10627_11_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram1_run32.bind (run row10627Orientation.signs 10 0x21833280815082403240512085b682b642b65086))).map Grid.toRows)
private def box10627_11_gram1_run64 : Option (Grid 12) := box10627_11_gram1_run64Rows.map Grid.ofRows
private theorem box10627_11_gram1_run64_eq : (box10627_11_gram1_run32.bind (run row10627Orientation.signs 10 0x21833280815082403240512085b682b642b65086)) = box10627_11_gram1_run64 := by decide +kernel

private theorem box10627_11_gram1_run : box10627_11_gram0_left.bind (run row10627Orientation.signs 74 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5a2b582b5ba855062a05260524031438060a885b686b5a2b5ba855062a0524031438060a885b686b5a2b5ba85a05285b686b5a2b5ba85437185b654b674a686a4) = box10627_11_gram1_run64 :=
  run_from_eq row10627Orientation.signs 32 42 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5a2b582b5ba855062a05260524031438060a885b686b5a2b5ba855062a0524031438060a885b686b5a2b5ba85a05285b686b5a2b5ba85437185b654b674a686a4 box10627_11_gram1_run0_eq (run_from_eq row10627Orientation.signs 32 10 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5 box10627_11_gram1_run32_eq (box10627_11_gram1_run64_eq))

def box10627_11_gram1 : Tree 12 := .close 74 0x21833280815082403240512085b682b642b6508686b542a5b465826551946052403164a054804380865085b6a08686b5a2b5ba855062605240314380865060a885b686b55062a05260524031438060a885b686b5a2b582b5ba855062a05260524031438060a885b686b5a2b5ba855062a0524031438060a885b686b5a2b5ba85a05285b686b5a2b5ba85437185b654b674a686a4
private theorem box10627_11_gram1_checked : box10627_11_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram0_left = true :=
  Tree.checkToFrom_close_eq box10627_11_gram1_run (by decide +kernel)

private def box10627_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram0_right.bind (run row10627Orientation.signs 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10627_11_gram2_run0 : Option (Grid 12) := box10627_11_gram2_run0Rows.map Grid.ofRows
private theorem box10627_11_gram2_run0_eq : (box10627_11_gram0_right.bind (run row10627Orientation.signs 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380)) = box10627_11_gram2_run0 := by decide +kernel

private theorem box10627_11_gram2_run : box10627_11_gram0_right.bind (run row10627Orientation.signs 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380) = box10627_11_gram2_run0 :=
  box10627_11_gram2_run0_eq

private def box10627_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram2_run0 0 0 4 5 (102184143185146) false).map Grid.toRows)
private def box10627_11_gram2_left : Option (Grid 12) := box10627_11_gram2_leftRows.map Grid.ofRows
private theorem box10627_11_gram2_left_eq : splitChild? row10627Orientation.signs box10627_11_gram2_run0 0 0 4 5 (102184143185146) false = box10627_11_gram2_left := by decide +kernel

private def box10627_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram2_run0 0 0 4 5 (102184143185146) true).map Grid.toRows)
private def box10627_11_gram2_right : Option (Grid 12) := box10627_11_gram2_rightRows.map Grid.ofRows
private theorem box10627_11_gram2_right_eq : splitChild? row10627Orientation.signs box10627_11_gram2_run0 0 0 4 5 (102184143185146) true = box10627_11_gram2_right := by decide +kernel

private def box10627_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram2_left.bind (run row10627Orientation.signs 8 0x40314380431040314310403143804310))).map Grid.toRows)
private def box10627_11_gram3_run0 : Option (Grid 12) := box10627_11_gram3_run0Rows.map Grid.ofRows
private theorem box10627_11_gram3_run0_eq : (box10627_11_gram2_left.bind (run row10627Orientation.signs 8 0x40314380431040314310403143804310)) = box10627_11_gram3_run0 := by decide +kernel

private theorem box10627_11_gram3_run : box10627_11_gram2_left.bind (run row10627Orientation.signs 8 0x40314380431040314310403143804310) = box10627_11_gram3_run0 :=
  box10627_11_gram3_run0_eq

private def box10627_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram3_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box10627_11_gram3_left : Option (Grid 12) := box10627_11_gram3_leftRows.map Grid.ofRows
private theorem box10627_11_gram3_left_eq : splitChild? row10627Orientation.signs box10627_11_gram3_run0 0 0 4 6 (-73001715535640) false = box10627_11_gram3_left := by decide +kernel

private def box10627_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram3_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box10627_11_gram3_right : Option (Grid 12) := box10627_11_gram3_rightRows.map Grid.ofRows
private theorem box10627_11_gram3_right_eq : splitChild? row10627Orientation.signs box10627_11_gram3_run0 0 0 4 6 (-73001715535640) true = box10627_11_gram3_right := by decide +kernel

private theorem box10627_11_gram4_run : box10627_11_gram3_left.bind (run row10627Orientation.signs 0 0x0) = box10627_11_gram3_left :=
  run_from_zero row10627Orientation.signs 0 box10627_11_gram3_left

private def box10627_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram3_left 0 0 4 5 (64933217643737) false).map Grid.toRows)
private def box10627_11_gram4_left : Option (Grid 12) := box10627_11_gram4_leftRows.map Grid.ofRows
private theorem box10627_11_gram4_left_eq : splitChild? row10627Orientation.signs box10627_11_gram3_left 0 0 4 5 (64933217643737) false = box10627_11_gram4_left := by decide +kernel

private def box10627_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_11_gram3_left 0 0 4 5 (64933217643737) true).map Grid.toRows)
private def box10627_11_gram4_right : Option (Grid 12) := box10627_11_gram4_rightRows.map Grid.ofRows
private theorem box10627_11_gram4_right_eq : splitChild? row10627Orientation.signs box10627_11_gram3_left 0 0 4 5 (64933217643737) true = box10627_11_gram4_right := by decide +kernel

private def box10627_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram4_left.bind (run row10627Orientation.signs 11 0x80545062605285b66084506286a060a886b5a0548540))).map Grid.toRows)
private def box10627_11_gram5_run0 : Option (Grid 12) := box10627_11_gram5_run0Rows.map Grid.ofRows
private theorem box10627_11_gram5_run0_eq : (box10627_11_gram4_left.bind (run row10627Orientation.signs 11 0x80545062605285b66084506286a060a886b5a0548540)) = box10627_11_gram5_run0 := by decide +kernel

private theorem box10627_11_gram5_run : box10627_11_gram4_left.bind (run row10627Orientation.signs 11 0x80545062605285b66084506286a060a886b5a0548540) = box10627_11_gram5_run0 :=
  box10627_11_gram5_run0_eq

def box10627_11_gram5 : Tree 12 := .close 11 0x80545062605285b66084506286a060a886b5a0548540
private theorem box10627_11_gram5_checked : box10627_11_gram5.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box10627_11_gram5_run (by decide +kernel)

private def box10627_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram4_right.bind (run row10627Orientation.signs 21 0x2065608450848054506260a885b686b585b6864060525042403186a0432042a5a052a2b5ba8542658594))).map Grid.toRows)
private def box10627_11_gram6_run0 : Option (Grid 12) := box10627_11_gram6_run0Rows.map Grid.ofRows
private theorem box10627_11_gram6_run0_eq : (box10627_11_gram4_right.bind (run row10627Orientation.signs 21 0x2065608450848054506260a885b686b585b6864060525042403186a0432042a5a052a2b5ba8542658594)) = box10627_11_gram6_run0 := by decide +kernel

private theorem box10627_11_gram6_run : box10627_11_gram4_right.bind (run row10627Orientation.signs 21 0x2065608450848054506260a885b686b585b6864060525042403186a0432042a5a052a2b5ba8542658594) = box10627_11_gram6_run0 :=
  box10627_11_gram6_run0_eq

def box10627_11_gram6 : Tree 12 := .close 21 0x2065608450848054506260a885b686b585b6864060525042403186a0432042a5a052a2b5ba8542658594
private theorem box10627_11_gram6_checked : box10627_11_gram6.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box10627_11_gram6_run (by decide +kernel)

def box10627_11_gram4 : Tree 12 := .split 0 0x0 4 5 (64933217643737) box10627_11_gram5 box10627_11_gram6
private theorem box10627_11_gram4_checked : box10627_11_gram4.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box10627_11_gram4_run box10627_11_gram4_left_eq box10627_11_gram4_right_eq box10627_11_gram5_checked box10627_11_gram6_checked

private def box10627_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram3_right.bind (run row10627Orientation.signs 17 0x805450626052548060a885b686b55062a052864060a885b686b5a2b5ba8585b68640))).map Grid.toRows)
private def box10627_11_gram7_run0 : Option (Grid 12) := box10627_11_gram7_run0Rows.map Grid.ofRows
private theorem box10627_11_gram7_run0_eq : (box10627_11_gram3_right.bind (run row10627Orientation.signs 17 0x805450626052548060a885b686b55062a052864060a885b686b5a2b5ba8585b68640)) = box10627_11_gram7_run0 := by decide +kernel

private theorem box10627_11_gram7_run : box10627_11_gram3_right.bind (run row10627Orientation.signs 17 0x805450626052548060a885b686b55062a052864060a885b686b5a2b5ba8585b68640) = box10627_11_gram7_run0 :=
  box10627_11_gram7_run0_eq

def box10627_11_gram7 : Tree 12 := .close 17 0x805450626052548060a885b686b55062a052864060a885b686b5a2b5ba8585b68640
private theorem box10627_11_gram7_checked : box10627_11_gram7.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box10627_11_gram7_run (by decide +kernel)

def box10627_11_gram3 : Tree 12 := .split 8 0x40314380431040314310403143804310 4 6 (-73001715535640) box10627_11_gram4 box10627_11_gram7
private theorem box10627_11_gram3_checked : box10627_11_gram3.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box10627_11_gram3_run box10627_11_gram3_left_eq box10627_11_gram3_right_eq box10627_11_gram4_checked box10627_11_gram7_checked

private def box10627_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_11_gram2_right.bind (run row10627Orientation.signs 5 0x432042104083432042a5))).map Grid.toRows)
private def box10627_11_gram8_run0 : Option (Grid 12) := box10627_11_gram8_run0Rows.map Grid.ofRows
private theorem box10627_11_gram8_run0_eq : (box10627_11_gram2_right.bind (run row10627Orientation.signs 5 0x432042104083432042a5)) = box10627_11_gram8_run0 := by decide +kernel

private theorem box10627_11_gram8_run : box10627_11_gram2_right.bind (run row10627Orientation.signs 5 0x432042104083432042a5) = box10627_11_gram8_run0 :=
  box10627_11_gram8_run0_eq

def box10627_11_gram8 : Tree 12 := .close 5 0x432042104083432042a5
private theorem box10627_11_gram8_checked : box10627_11_gram8.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box10627_11_gram8_run (by decide +kernel)

def box10627_11_gram2 : Tree 12 := .split 29 0x40314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380431040314380 4 5 (102184143185146) box10627_11_gram3 box10627_11_gram8
private theorem box10627_11_gram2_checked : box10627_11_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10627_11_gram2_run box10627_11_gram2_left_eq box10627_11_gram2_right_eq box10627_11_gram3_checked box10627_11_gram8_checked

def box10627_11_gram0 : Tree 12 := .split 14 0xa052605221303210a2b5ba85506260525062605221303210a0835062 4 6 (-118321138968951) box10627_11_gram1 box10627_11_gram2
private theorem box10627_11_gram0_checked : box10627_11_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_11_start = true :=
  Tree.checkToFrom_split_eq box10627_11_gram0_run box10627_11_gram0_left_eq box10627_11_gram0_right_eq box10627_11_gram1_checked box10627_11_gram2_checked

def box10627_11 : CoherenceTree 12 := .box box10627_11_gram0

theorem box10627_11_checked : box10627_11.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box10627_11_gram0)
    box10627_11_start_eq box10627_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
