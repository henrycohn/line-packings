module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_20_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram216_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_20_gram217_run0 : Option (Grid 12) := box19941_20_gram217_run0Rows.map Grid.ofRows
private theorem box19941_20_gram217_run0_eq : (box19941_20_gram216_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_20_gram217_run0 := by decide +kernel

private theorem box19941_20_gram217_run : box19941_20_gram216_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_20_gram217_run0 :=
  box19941_20_gram217_run0_eq

private def box19941_20_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram217_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram217_left : Option (Grid 12) := box19941_20_gram217_leftRows.map Grid.ofRows
private theorem box19941_20_gram217_left_eq : splitChild? row19941Orientation.signs box19941_20_gram217_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram217_left := by decide +kernel

private def box19941_20_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram217_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram217_right : Option (Grid 12) := box19941_20_gram217_rightRows.map Grid.ofRows
private theorem box19941_20_gram217_right_eq : splitChild? row19941Orientation.signs box19941_20_gram217_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram217_right := by decide +kernel

private theorem box19941_20_gram218_run : box19941_20_gram217_left.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram217_left :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram217_left

private def box19941_20_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram217_left 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram218_left : Option (Grid 12) := box19941_20_gram218_leftRows.map Grid.ofRows
private theorem box19941_20_gram218_left_eq : splitChild? row19941Orientation.signs box19941_20_gram217_left 0 0 4 11 (47313374026382) false = box19941_20_gram218_left := by decide +kernel

private def box19941_20_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram217_left 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram218_right : Option (Grid 12) := box19941_20_gram218_rightRows.map Grid.ofRows
private theorem box19941_20_gram218_right_eq : splitChild? row19941Orientation.signs box19941_20_gram217_left 0 0 4 11 (47313374026382) true = box19941_20_gram218_right := by decide +kernel

private def box19941_20_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram218_left.bind (run row19941Orientation.signs 1 0x43ba))).map Grid.toRows)
private def box19941_20_gram219_run0 : Option (Grid 12) := box19941_20_gram219_run0Rows.map Grid.ofRows
private theorem box19941_20_gram219_run0_eq : (box19941_20_gram218_left.bind (run row19941Orientation.signs 1 0x43ba)) = box19941_20_gram219_run0 := by decide +kernel

private theorem box19941_20_gram219_run : box19941_20_gram218_left.bind (run row19941Orientation.signs 1 0x43ba) = box19941_20_gram219_run0 :=
  box19941_20_gram219_run0_eq

private def box19941_20_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram219_run0 0 0 1 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram219_left : Option (Grid 12) := box19941_20_gram219_leftRows.map Grid.ofRows
private theorem box19941_20_gram219_left_eq : splitChild? row19941Orientation.signs box19941_20_gram219_run0 0 0 1 11 (81674856769580) false = box19941_20_gram219_left := by decide +kernel

private def box19941_20_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram219_run0 0 0 1 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram219_right : Option (Grid 12) := box19941_20_gram219_rightRows.map Grid.ofRows
private theorem box19941_20_gram219_right_eq : splitChild? row19941Orientation.signs box19941_20_gram219_run0 0 0 1 11 (81674856769580) true = box19941_20_gram219_right := by decide +kernel

private def box19941_20_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram219_left.bind (run row19941Orientation.signs 32 0x546064506540652060b4b65260526532b671b25164b02150b73063206120b310b7a36052653270b150b140b1a3415341b0316520a1b450b454b3b043b65254b143b1b051))).map Grid.toRows)
private def box19941_20_gram220_run0 : Option (Grid 12) := box19941_20_gram220_run0Rows.map Grid.ofRows
private theorem box19941_20_gram220_run0_eq : (box19941_20_gram219_left.bind (run row19941Orientation.signs 32 0x546064506540652060b4b65260526532b671b25164b02150b73063206120b310b7a36052653270b150b140b1a3415341b0316520a1b450b454b3b043b65254b143b1b051)) = box19941_20_gram220_run0 := by decide +kernel

private def box19941_20_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram220_run0.bind (run row19941Orientation.signs 2 0x54606450))).map Grid.toRows)
private def box19941_20_gram220_run32 : Option (Grid 12) := box19941_20_gram220_run32Rows.map Grid.ofRows
private theorem box19941_20_gram220_run32_eq : (box19941_20_gram220_run0.bind (run row19941Orientation.signs 2 0x54606450)) = box19941_20_gram220_run32 := by decide +kernel

private theorem box19941_20_gram220_run : box19941_20_gram219_left.bind (run row19941Orientation.signs 34 0x546064506540652060b4b65260526532b671b25164b02150b73063206120b310b7a36052653270b150b140b1a3415341b0316520a1b450b454b3b043b65254b143b1b051) = box19941_20_gram220_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x546064506540652060b4b65260526532b671b25164b02150b73063206120b310b7a36052653270b150b140b1a3415341b0316520a1b450b454b3b043b65254b143b1b051 box19941_20_gram220_run0_eq (box19941_20_gram220_run32_eq)

def box19941_20_gram220 : Tree 12 := .close 34 0x546064506540652060b4b65260526532b671b25164b02150b73063206120b310b7a36052653270b150b140b1a3415341b0316520a1b450b454b3b043b65254b143b1b051
private theorem box19941_20_gram220_checked : box19941_20_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram219_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram220_run (by decide +kernel)

private def box19941_20_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram219_right.bind (run row19941Orientation.signs 19 0x70b474306532632070b4b7a3a0436052a341b0415041743140314351a2b5a5b4a1b454b1b051))).map Grid.toRows)
private def box19941_20_gram221_run0 : Option (Grid 12) := box19941_20_gram221_run0Rows.map Grid.ofRows
private theorem box19941_20_gram221_run0_eq : (box19941_20_gram219_right.bind (run row19941Orientation.signs 19 0x70b474306532632070b4b7a3a0436052a341b0415041743140314351a2b5a5b4a1b454b1b051)) = box19941_20_gram221_run0 := by decide +kernel

private theorem box19941_20_gram221_run : box19941_20_gram219_right.bind (run row19941Orientation.signs 19 0x70b474306532632070b4b7a3a0436052a341b0415041743140314351a2b5a5b4a1b454b1b051) = box19941_20_gram221_run0 :=
  box19941_20_gram221_run0_eq

private def box19941_20_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram221_run0 0 0 3 11 (-104582511931713) false).map Grid.toRows)
private def box19941_20_gram221_left : Option (Grid 12) := box19941_20_gram221_leftRows.map Grid.ofRows
private theorem box19941_20_gram221_left_eq : splitChild? row19941Orientation.signs box19941_20_gram221_run0 0 0 3 11 (-104582511931713) false = box19941_20_gram221_left := by decide +kernel

private def box19941_20_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram221_run0 0 0 3 11 (-104582511931713) true).map Grid.toRows)
private def box19941_20_gram221_right : Option (Grid 12) := box19941_20_gram221_rightRows.map Grid.ofRows
private theorem box19941_20_gram221_right_eq : splitChild? row19941Orientation.signs box19941_20_gram221_run0 0 0 3 11 (-104582511931713) true = box19941_20_gram221_right := by decide +kernel

private def box19941_20_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram221_left.bind (run row19941Orientation.signs 32 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0b680b6a7869484b064b0a6306320b6a780a3a253605250b1b671a051a63063206120a1b5a0b4a5b3a0b3b0736052a5b15041403143baa8b3a1b370b3b7a3b073))).map Grid.toRows)
private def box19941_20_gram222_run0 : Option (Grid 12) := box19941_20_gram222_run0Rows.map Grid.ofRows
private theorem box19941_20_gram222_run0_eq : (box19941_20_gram221_left.bind (run row19941Orientation.signs 32 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0b680b6a7869484b064b0a6306320b6a780a3a253605250b1b671a051a63063206120a1b5a0b4a5b3a0b3b0736052a5b15041403143baa8b3a1b370b3b7a3b073)) = box19941_20_gram222_run0 := by decide +kernel

private def box19941_20_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram222_run0.bind (run row19941Orientation.signs 18 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0))).map Grid.toRows)
private def box19941_20_gram222_run32 : Option (Grid 12) := box19941_20_gram222_run32Rows.map Grid.ofRows
private theorem box19941_20_gram222_run32_eq : (box19941_20_gram222_run0.bind (run row19941Orientation.signs 18 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0)) = box19941_20_gram222_run32 := by decide +kernel

private theorem box19941_20_gram222_run : box19941_20_gram221_left.bind (run row19941Orientation.signs 50 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0b680b6a7869484b064b0a6306320b6a780a3a253605250b1b671a051a63063206120a1b5a0b4a5b3a0b3b0736052a5b15041403143baa8b3a1b370b3b7a3b073) = box19941_20_gram222_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0b680b6a7869484b064b0a6306320b6a780a3a253605250b1b671a051a63063206120a1b5a0b4a5b3a0b3b0736052a5b15041403143baa8b3a1b370b3b7a3b073 box19941_20_gram222_run0_eq (box19941_20_gram222_run32_eq)

def box19941_20_gram222 : Tree 12 := .close 50 0xb6535362653263b032a0a0b3b6a3a263a063b05163b0b630b0545062b68060b4869464b0b680b6a7869484b064b0a6306320b6a780a3a253605250b1b671a051a63063206120a1b5a0b4a5b3a0b3b0736052a5b15041403143baa8b3a1b370b3b7a3b073
private theorem box19941_20_gram222_checked : box19941_20_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram221_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram222_run (by decide +kernel)

private def box19941_20_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram221_right.bind (run row19941Orientation.signs 3 0x10b3b04343b1))).map Grid.toRows)
private def box19941_20_gram223_run0 : Option (Grid 12) := box19941_20_gram223_run0Rows.map Grid.ofRows
private theorem box19941_20_gram223_run0_eq : (box19941_20_gram221_right.bind (run row19941Orientation.signs 3 0x10b3b04343b1)) = box19941_20_gram223_run0 := by decide +kernel

private theorem box19941_20_gram223_run : box19941_20_gram221_right.bind (run row19941Orientation.signs 3 0x10b3b04343b1) = box19941_20_gram223_run0 :=
  box19941_20_gram223_run0_eq

def box19941_20_gram223 : Tree 12 := .close 3 0x10b3b04343b1
private theorem box19941_20_gram223_checked : box19941_20_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram221_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram223_run (by decide +kernel)

def box19941_20_gram221 : Tree 12 := .split 19 0x70b474306532632070b4b7a3a0436052a341b0415041743140314351a2b5a5b4a1b454b1b051 3 11 (-104582511931713) box19941_20_gram222 box19941_20_gram223
private theorem box19941_20_gram221_checked : box19941_20_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram219_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram221_run box19941_20_gram221_left_eq box19941_20_gram221_right_eq box19941_20_gram222_checked box19941_20_gram223_checked

def box19941_20_gram219 : Tree 12 := .split 1 0x43ba 1 11 (81674856769580) box19941_20_gram220 box19941_20_gram221
private theorem box19941_20_gram219_checked : box19941_20_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram219_run box19941_20_gram219_left_eq box19941_20_gram219_right_eq box19941_20_gram220_checked box19941_20_gram221_checked

private theorem box19941_20_gram224_run : box19941_20_gram218_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram218_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram218_right

private def box19941_20_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram218_right 0 0 1 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram224_left : Option (Grid 12) := box19941_20_gram224_leftRows.map Grid.ofRows
private theorem box19941_20_gram224_left_eq : splitChild? row19941Orientation.signs box19941_20_gram218_right 0 0 1 11 (81674856769580) false = box19941_20_gram224_left := by decide +kernel

private def box19941_20_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram218_right 0 0 1 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram224_right : Option (Grid 12) := box19941_20_gram224_rightRows.map Grid.ofRows
private theorem box19941_20_gram224_right_eq : splitChild? row19941Orientation.signs box19941_20_gram218_right 0 0 1 11 (81674856769580) true = box19941_20_gram224_right := by decide +kernel

private def box19941_20_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram224_left.bind (run row19941Orientation.signs 17 0x75bab75470514031743075ba43bab7547051743075baa5b14351a1b454b1b051b731))).map Grid.toRows)
private def box19941_20_gram225_run0 : Option (Grid 12) := box19941_20_gram225_run0Rows.map Grid.ofRows
private theorem box19941_20_gram225_run0_eq : (box19941_20_gram224_left.bind (run row19941Orientation.signs 17 0x75bab75470514031743075ba43bab7547051743075baa5b14351a1b454b1b051b731)) = box19941_20_gram225_run0 := by decide +kernel

private theorem box19941_20_gram225_run : box19941_20_gram224_left.bind (run row19941Orientation.signs 17 0x75bab75470514031743075ba43bab7547051743075baa5b14351a1b454b1b051b731) = box19941_20_gram225_run0 :=
  box19941_20_gram225_run0_eq

private def box19941_20_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram225_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram225_left : Option (Grid 12) := box19941_20_gram225_leftRows.map Grid.ofRows
private theorem box19941_20_gram225_left_eq : splitChild? row19941Orientation.signs box19941_20_gram225_run0 0 0 4 11 (58767201607448) false = box19941_20_gram225_left := by decide +kernel

private def box19941_20_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram225_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram225_right : Option (Grid 12) := box19941_20_gram225_rightRows.map Grid.ofRows
private theorem box19941_20_gram225_right_eq : splitChild? row19941Orientation.signs box19941_20_gram225_run0 0 0 4 11 (58767201607448) true = box19941_20_gram225_right := by decide +kernel

private def box19941_20_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram225_left.bind (run row19941Orientation.signs 32 0x6540652060b4b65260526532b671b25164502150b730632061206052653270b150b140b1b0316320b073605250b17051b34175bab754b0734351705175baa5b454b1))).map Grid.toRows)
private def box19941_20_gram226_run0 : Option (Grid 12) := box19941_20_gram226_run0Rows.map Grid.ofRows
private theorem box19941_20_gram226_run0_eq : (box19941_20_gram225_left.bind (run row19941Orientation.signs 32 0x6540652060b4b65260526532b671b25164502150b730632061206052653270b150b140b1b0316320b073605250b17051b34175bab754b0734351705175baa5b454b1)) = box19941_20_gram226_run0 := by decide +kernel

private def box19941_20_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram226_run0.bind (run row19941Orientation.signs 1 0x6540))).map Grid.toRows)
private def box19941_20_gram226_run32 : Option (Grid 12) := box19941_20_gram226_run32Rows.map Grid.ofRows
private theorem box19941_20_gram226_run32_eq : (box19941_20_gram226_run0.bind (run row19941Orientation.signs 1 0x6540)) = box19941_20_gram226_run32 := by decide +kernel

private theorem box19941_20_gram226_run : box19941_20_gram225_left.bind (run row19941Orientation.signs 33 0x6540652060b4b65260526532b671b25164502150b730632061206052653270b150b140b1b0316320b073605250b17051b34175bab754b0734351705175baa5b454b1) = box19941_20_gram226_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x6540652060b4b65260526532b671b25164502150b730632061206052653270b150b140b1b0316320b073605250b17051b34175bab754b0734351705175baa5b454b1 box19941_20_gram226_run0_eq (box19941_20_gram226_run32_eq)

def box19941_20_gram226 : Tree 12 := .close 33 0x6540652060b4b65260526532b671b25164502150b730632061206052653270b150b140b1b0316320b073605250b17051b34175bab754b0734351705175baa5b454b1
private theorem box19941_20_gram226_checked : box19941_20_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram226_run (by decide +kernel)

private def box19941_20_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram225_right.bind (run row19941Orientation.signs 32 0x65406430652060b454b3b6526052653243b1b671b25143b02150b730632061206052653250b140b16571b03171bab754b0737051b34175ba74ba43ba71baa5b4a1b4b75474b154b17430))).map Grid.toRows)
private def box19941_20_gram227_run0 : Option (Grid 12) := box19941_20_gram227_run0Rows.map Grid.ofRows
private theorem box19941_20_gram227_run0_eq : (box19941_20_gram225_right.bind (run row19941Orientation.signs 32 0x65406430652060b454b3b6526052653243b1b671b25143b02150b730632061206052653250b140b16571b03171bab754b0737051b34175ba74ba43ba71baa5b4a1b4b75474b154b17430)) = box19941_20_gram227_run0 := by decide +kernel

private def box19941_20_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram227_run0.bind (run row19941Orientation.signs 5 0x65406430652060b454b3))).map Grid.toRows)
private def box19941_20_gram227_run32 : Option (Grid 12) := box19941_20_gram227_run32Rows.map Grid.ofRows
private theorem box19941_20_gram227_run32_eq : (box19941_20_gram227_run0.bind (run row19941Orientation.signs 5 0x65406430652060b454b3)) = box19941_20_gram227_run32 := by decide +kernel

private theorem box19941_20_gram227_run : box19941_20_gram225_right.bind (run row19941Orientation.signs 37 0x65406430652060b454b3b6526052653243b1b671b25143b02150b730632061206052653250b140b16571b03171bab754b0737051b34175ba74ba43ba71baa5b4a1b4b75474b154b17430) = box19941_20_gram227_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x65406430652060b454b3b6526052653243b1b671b25143b02150b730632061206052653250b140b16571b03171bab754b0737051b34175ba74ba43ba71baa5b4a1b4b75474b154b17430 box19941_20_gram227_run0_eq (box19941_20_gram227_run32_eq)

def box19941_20_gram227 : Tree 12 := .close 37 0x65406430652060b454b3b6526052653243b1b671b25143b02150b730632061206052653250b140b16571b03171bab754b0737051b34175ba74ba43ba71baa5b4a1b4b75474b154b17430
private theorem box19941_20_gram227_checked : box19941_20_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram227_run (by decide +kernel)

def box19941_20_gram225 : Tree 12 := .split 17 0x75bab75470514031743075ba43bab7547051743075baa5b14351a1b454b1b051b731 4 11 (58767201607448) box19941_20_gram226 box19941_20_gram227
private theorem box19941_20_gram225_checked : box19941_20_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram225_run box19941_20_gram225_left_eq box19941_20_gram225_right_eq box19941_20_gram226_checked box19941_20_gram227_checked

private def box19941_20_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram224_right.bind (run row19941Orientation.signs 29 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b3a341743075baa5b170814351a1b487b381b354b1b251b051b731))).map Grid.toRows)
private def box19941_20_gram228_run0 : Option (Grid 12) := box19941_20_gram228_run0Rows.map Grid.ofRows
private theorem box19941_20_gram228_run0_eq : (box19941_20_gram224_right.bind (run row19941Orientation.signs 29 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b3a341743075baa5b170814351a1b487b381b354b1b251b051b731)) = box19941_20_gram228_run0 := by decide +kernel

private theorem box19941_20_gram228_run : box19941_20_gram224_right.bind (run row19941Orientation.signs 29 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b3a341743075baa5b170814351a1b487b381b354b1b251b051b731) = box19941_20_gram228_run0 :=
  box19941_20_gram228_run0_eq

private def box19941_20_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram228_run0 0 0 3 11 (-104582511931713) false).map Grid.toRows)
private def box19941_20_gram228_left : Option (Grid 12) := box19941_20_gram228_leftRows.map Grid.ofRows
private theorem box19941_20_gram228_left_eq : splitChild? row19941Orientation.signs box19941_20_gram228_run0 0 0 3 11 (-104582511931713) false = box19941_20_gram228_left := by decide +kernel

private def box19941_20_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram228_run0 0 0 3 11 (-104582511931713) true).map Grid.toRows)
private def box19941_20_gram228_right : Option (Grid 12) := box19941_20_gram228_rightRows.map Grid.ofRows
private theorem box19941_20_gram228_right_eq : splitChild? row19941Orientation.signs box19941_20_gram228_run0 0 0 3 11 (-104582511931713) true = box19941_20_gram228_right := by decide +kernel

private def box19941_20_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram228_left.bind (run row19941Orientation.signs 17 0x6532632080736052653250b1632087b3b073605250b1b73070b3b073708187b381b3))).map Grid.toRows)
private def box19941_20_gram229_run0 : Option (Grid 12) := box19941_20_gram229_run0Rows.map Grid.ofRows
private theorem box19941_20_gram229_run0_eq : (box19941_20_gram228_left.bind (run row19941Orientation.signs 17 0x6532632080736052653250b1632087b3b073605250b1b73070b3b073708187b381b3)) = box19941_20_gram229_run0 := by decide +kernel

private theorem box19941_20_gram229_run : box19941_20_gram228_left.bind (run row19941Orientation.signs 17 0x6532632080736052653250b1632087b3b073605250b1b73070b3b073708187b381b3) = box19941_20_gram229_run0 :=
  box19941_20_gram229_run0_eq

private def box19941_20_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram229_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram229_left : Option (Grid 12) := box19941_20_gram229_leftRows.map Grid.ofRows
private theorem box19941_20_gram229_left_eq : splitChild? row19941Orientation.signs box19941_20_gram229_run0 0 0 4 11 (58767201607448) false = box19941_20_gram229_left := by decide +kernel

private def box19941_20_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram229_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram229_right : Option (Grid 12) := box19941_20_gram229_rightRows.map Grid.ofRows
private theorem box19941_20_gram229_right_eq : splitChild? row19941Orientation.signs box19941_20_gram229_run0 0 0 4 11 (58767201607448) true = box19941_20_gram229_right := by decide +kernel

private def box19941_20_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram229_left.bind (run row19941Orientation.signs 28 0x869464b0b680b6a7869484b064b0b680a63060b48694a341403184b064b0b6a7a653b6714351a051a3414031612043ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_20_gram230_run0 : Option (Grid 12) := box19941_20_gram230_run0Rows.map Grid.ofRows
private theorem box19941_20_gram230_run0_eq : (box19941_20_gram229_left.bind (run row19941Orientation.signs 28 0x869464b0b680b6a7869484b064b0b680a63060b48694a341403184b064b0b6a7a653b6714351a051a3414031612043ba71baa5b4a1b454b1)) = box19941_20_gram230_run0 := by decide +kernel

private theorem box19941_20_gram230_run : box19941_20_gram229_left.bind (run row19941Orientation.signs 28 0x869464b0b680b6a7869484b064b0b680a63060b48694a341403184b064b0b6a7a653b6714351a051a3414031612043ba71baa5b4a1b454b1) = box19941_20_gram230_run0 :=
  box19941_20_gram230_run0_eq

private def box19941_20_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram230_run0 0 0 1 11 (87401770560113) false).map Grid.toRows)
private def box19941_20_gram230_left : Option (Grid 12) := box19941_20_gram230_leftRows.map Grid.ofRows
private theorem box19941_20_gram230_left_eq : splitChild? row19941Orientation.signs box19941_20_gram230_run0 0 0 1 11 (87401770560113) false = box19941_20_gram230_left := by decide +kernel

private def box19941_20_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram230_run0 0 0 1 11 (87401770560113) true).map Grid.toRows)
private def box19941_20_gram230_right : Option (Grid 12) := box19941_20_gram230_rightRows.map Grid.ofRows
private theorem box19941_20_gram230_right_eq : splitChild? row19941Orientation.signs box19941_20_gram230_run0 0 0 1 11 (87401770560113) true = box19941_20_gram230_right := by decide +kernel

private def box19941_20_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram230_left.bind (run row19941Orientation.signs 23 0x605265b1b6a1613061ba60b4b654653264b1b6a163b061b0b630a1b461b460b4b654605254b150b1b05164b0b680))).map Grid.toRows)
private def box19941_20_gram231_run0 : Option (Grid 12) := box19941_20_gram231_run0Rows.map Grid.ofRows
private theorem box19941_20_gram231_run0_eq : (box19941_20_gram230_left.bind (run row19941Orientation.signs 23 0x605265b1b6a1613061ba60b4b654653264b1b6a163b061b0b630a1b461b460b4b654605254b150b1b05164b0b680)) = box19941_20_gram231_run0 := by decide +kernel

private theorem box19941_20_gram231_run : box19941_20_gram230_left.bind (run row19941Orientation.signs 23 0x605265b1b6a1613061ba60b4b654653264b1b6a163b061b0b630a1b461b460b4b654605254b150b1b05164b0b680) = box19941_20_gram231_run0 :=
  box19941_20_gram231_run0_eq

def box19941_20_gram231 : Tree 12 := .close 23 0x605265b1b6a1613061ba60b4b654653264b1b6a163b061b0b630a1b461b460b4b654605254b150b1b05164b0b680
private theorem box19941_20_gram231_checked : box19941_20_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram230_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram231_run (by decide +kernel)

private def box19941_20_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram230_right.bind (run row19941Orientation.signs 16 0x631061ba60b4b65461526052653264b063b060b4b654605254b150b1b051b680))).map Grid.toRows)
private def box19941_20_gram232_run0 : Option (Grid 12) := box19941_20_gram232_run0Rows.map Grid.ofRows
private theorem box19941_20_gram232_run0_eq : (box19941_20_gram230_right.bind (run row19941Orientation.signs 16 0x631061ba60b4b65461526052653264b063b060b4b654605254b150b1b051b680)) = box19941_20_gram232_run0 := by decide +kernel

private theorem box19941_20_gram232_run : box19941_20_gram230_right.bind (run row19941Orientation.signs 16 0x631061ba60b4b65461526052653264b063b060b4b654605254b150b1b051b680) = box19941_20_gram232_run0 :=
  box19941_20_gram232_run0_eq

def box19941_20_gram232 : Tree 12 := .close 16 0x631061ba60b4b65461526052653264b063b060b4b654605254b150b1b051b680
private theorem box19941_20_gram232_checked : box19941_20_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram230_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram232_run (by decide +kernel)

def box19941_20_gram230 : Tree 12 := .split 28 0x869464b0b680b6a7869484b064b0b680a63060b48694a341403184b064b0b6a7a653b6714351a051a3414031612043ba71baa5b4a1b454b1 1 11 (87401770560113) box19941_20_gram231 box19941_20_gram232
private theorem box19941_20_gram230_checked : box19941_20_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram229_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram230_run box19941_20_gram230_left_eq box19941_20_gram230_right_eq box19941_20_gram231_checked box19941_20_gram232_checked

private def box19941_20_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram229_right.bind (run row19941Orientation.signs 32 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754a6536152653264b174bab6a7637561b4b754a653653264b1b67174bab6a763756152653263756532a3416375b754a65375b175ba74ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_20_gram233_run0 : Option (Grid 12) := box19941_20_gram233_run0Rows.map Grid.ofRows
private theorem box19941_20_gram233_run0_eq : (box19941_20_gram229_right.bind (run row19941Orientation.signs 32 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754a6536152653264b174bab6a7637561b4b754a653653264b1b67174bab6a763756152653263756532a3416375b754a65375b175ba74ba71baa5b4a1b454b140b1)) = box19941_20_gram233_run0 := by decide +kernel

private def box19941_20_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram233_run0.bind (run row19941Orientation.signs 32 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754))).map Grid.toRows)
private def box19941_20_gram233_run32 : Option (Grid 12) := box19941_20_gram233_run32Rows.map Grid.ofRows
private theorem box19941_20_gram233_run32_eq : (box19941_20_gram233_run0.bind (run row19941Orientation.signs 32 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754)) = box19941_20_gram233_run32 := by decide +kernel

private def box19941_20_gram233_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram233_run32.bind (run row19941Orientation.signs 6 0xb054b06350626052653265b1))).map Grid.toRows)
private def box19941_20_gram233_run64 : Option (Grid 12) := box19941_20_gram233_run64Rows.map Grid.ofRows
private theorem box19941_20_gram233_run64_eq : (box19941_20_gram233_run32.bind (run row19941Orientation.signs 6 0xb054b06350626052653265b1)) = box19941_20_gram233_run64 := by decide +kernel

private theorem box19941_20_gram233_run : box19941_20_gram229_right.bind (run row19941Orientation.signs 70 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754a6536152653264b174bab6a7637561b4b754a653653264b1b67174bab6a763756152653263756532a3416375b754a65375b175ba74ba71baa5b4a1b454b140b1) = box19941_20_gram233_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754a6536152653264b174bab6a7637561b4b754a653653264b1b67174bab6a763756152653263756532a3416375b754a65375b175ba74ba71baa5b4a1b454b140b1 box19941_20_gram233_run0_eq (run_from_eq row19941Orientation.signs 32 6 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754 box19941_20_gram233_run32_eq (box19941_20_gram233_run64_eq))

def box19941_20_gram233 : Tree 12 := .close 70 0xb054b06350626052653265b150b140b1b6a163b0b630613061b460b4b654b054b0635062653264b1b6a163b0b6306130b6a7637561b460b4b754b654653264b174bab6a7a675637561b4b754a6536152653264b174bab6a7637561b4b754a653653264b1b67174bab6a763756152653263756532a3416375b754a65375b175ba74ba71baa5b4a1b454b140b1
private theorem box19941_20_gram233_checked : box19941_20_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram233_run (by decide +kernel)

def box19941_20_gram229 : Tree 12 := .split 17 0x6532632080736052653250b1632087b3b073605250b1b73070b3b073708187b381b3 4 11 (58767201607448) box19941_20_gram230 box19941_20_gram233
private theorem box19941_20_gram229_checked : box19941_20_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram228_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram229_run box19941_20_gram229_left_eq box19941_20_gram229_right_eq box19941_20_gram230_checked box19941_20_gram233_checked

private def box19941_20_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram228_right.bind (run row19941Orientation.signs 16 0xb031b02121b5b073b25353626532657170516120321075ba21b5b754a5b3b253))).map Grid.toRows)
private def box19941_20_gram234_run0 : Option (Grid 12) := box19941_20_gram234_run0Rows.map Grid.ofRows
private theorem box19941_20_gram234_run0_eq : (box19941_20_gram228_right.bind (run row19941Orientation.signs 16 0xb031b02121b5b073b25353626532657170516120321075ba21b5b754a5b3b253)) = box19941_20_gram234_run0 := by decide +kernel

private theorem box19941_20_gram234_run : box19941_20_gram228_right.bind (run row19941Orientation.signs 16 0xb031b02121b5b073b25353626532657170516120321075ba21b5b754a5b3b253) = box19941_20_gram234_run0 :=
  box19941_20_gram234_run0_eq

def box19941_20_gram234 : Tree 12 := .close 16 0xb031b02121b5b073b25353626532657170516120321075ba21b5b754a5b3b253
private theorem box19941_20_gram234_checked : box19941_20_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram234_run (by decide +kernel)

def box19941_20_gram228 : Tree 12 := .split 29 0x75ba74bab75475ba74bab75475ba74bab75475ba74bab75475ba74bab754a5b3a341743075baa5b170814351a1b487b381b354b1b251b051b731 3 11 (-104582511931713) box19941_20_gram229 box19941_20_gram234
private theorem box19941_20_gram228_checked : box19941_20_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram228_run box19941_20_gram228_left_eq box19941_20_gram228_right_eq box19941_20_gram229_checked box19941_20_gram234_checked

def box19941_20_gram224 : Tree 12 := .split 0 0x0 1 11 (81674856769580) box19941_20_gram225 box19941_20_gram228
private theorem box19941_20_gram224_checked : box19941_20_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram218_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram224_run box19941_20_gram224_left_eq box19941_20_gram224_right_eq box19941_20_gram225_checked box19941_20_gram228_checked

def box19941_20_gram218 : Tree 12 := .split 0 0x0 4 11 (47313374026382) box19941_20_gram219 box19941_20_gram224
private theorem box19941_20_gram218_checked : box19941_20_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram217_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram218_run box19941_20_gram218_left_eq box19941_20_gram218_right_eq box19941_20_gram219_checked box19941_20_gram224_checked

private def box19941_20_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram217_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1))).map Grid.toRows)
private def box19941_20_gram235_run0 : Option (Grid 12) := box19941_20_gram235_run0Rows.map Grid.ofRows
private theorem box19941_20_gram235_run0_eq : (box19941_20_gram217_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1)) = box19941_20_gram235_run0 := by decide +kernel

private theorem box19941_20_gram235_run : box19941_20_gram217_right.bind (run row19941Orientation.signs 5 0x312021b3b253215353b1) = box19941_20_gram235_run0 :=
  box19941_20_gram235_run0_eq

def box19941_20_gram235 : Tree 12 := .close 5 0x312021b3b253215353b1
private theorem box19941_20_gram235_checked : box19941_20_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram217_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram235_run (by decide +kernel)

def box19941_20_gram217 : Tree 12 := .split 1 0xb251 3 11 (-93128684350647) box19941_20_gram218 box19941_20_gram235
theorem box19941_20_gram217_checked : box19941_20_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram216_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram217_run box19941_20_gram217_left_eq box19941_20_gram217_right_eq box19941_20_gram218_checked box19941_20_gram235_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
