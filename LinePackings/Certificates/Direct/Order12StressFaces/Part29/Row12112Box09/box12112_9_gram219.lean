module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram218_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_9_gram219_run0 : Option (Grid 12) := box12112_9_gram219_run0Rows.map Grid.ofRows
private theorem box12112_9_gram219_run0_eq : (box12112_9_gram218_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_9_gram219_run0 := by decide +kernel

private theorem box12112_9_gram219_run : box12112_9_gram218_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_9_gram219_run0 :=
  box12112_9_gram219_run0_eq

private def box12112_9_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram219_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram219_left : Option (Grid 12) := box12112_9_gram219_leftRows.map Grid.ofRows
private theorem box12112_9_gram219_left_eq : splitChild? row12112Orientation.signs box12112_9_gram219_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram219_left := by decide +kernel

private def box12112_9_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram219_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram219_right : Option (Grid 12) := box12112_9_gram219_rightRows.map Grid.ofRows
private theorem box12112_9_gram219_right_eq : splitChild? row12112Orientation.signs box12112_9_gram219_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram219_right := by decide +kernel

private theorem box12112_9_gram220_run : box12112_9_gram219_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram219_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram219_left

private def box12112_9_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram219_left 0 0 2 3 (51356565551508) false).map Grid.toRows)
private def box12112_9_gram220_left : Option (Grid 12) := box12112_9_gram220_leftRows.map Grid.ofRows
private theorem box12112_9_gram220_left_eq : splitChild? row12112Orientation.signs box12112_9_gram219_left 0 0 2 3 (51356565551508) false = box12112_9_gram220_left := by decide +kernel

private def box12112_9_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram219_left 0 0 2 3 (51356565551508) true).map Grid.toRows)
private def box12112_9_gram220_right : Option (Grid 12) := box12112_9_gram220_rightRows.map Grid.ofRows
private theorem box12112_9_gram220_right_eq : splitChild? row12112Orientation.signs box12112_9_gram219_left 0 0 2 3 (51356565551508) true = box12112_9_gram220_right := by decide +kernel

private def box12112_9_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram220_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_9_gram221_run0 : Option (Grid 12) := box12112_9_gram221_run0Rows.map Grid.ofRows
private theorem box12112_9_gram221_run0_eq : (box12112_9_gram220_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_9_gram221_run0 := by decide +kernel

private theorem box12112_9_gram221_run : box12112_9_gram220_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_9_gram221_run0 :=
  box12112_9_gram221_run0_eq

private def box12112_9_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram221_run0 0 0 3 6 (-59145494875108) false).map Grid.toRows)
private def box12112_9_gram221_left : Option (Grid 12) := box12112_9_gram221_leftRows.map Grid.ofRows
private theorem box12112_9_gram221_left_eq : splitChild? row12112Orientation.signs box12112_9_gram221_run0 0 0 3 6 (-59145494875108) false = box12112_9_gram221_left := by decide +kernel

private def box12112_9_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram221_run0 0 0 3 6 (-59145494875108) true).map Grid.toRows)
private def box12112_9_gram221_right : Option (Grid 12) := box12112_9_gram221_rightRows.map Grid.ofRows
private theorem box12112_9_gram221_right_eq : splitChild? row12112Orientation.signs box12112_9_gram221_run0 0 0 3 6 (-59145494875108) true = box12112_9_gram221_right := by decide +kernel

private def box12112_9_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram221_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_9_gram222_run0 : Option (Grid 12) := box12112_9_gram222_run0Rows.map Grid.ofRows
private theorem box12112_9_gram222_run0_eq : (box12112_9_gram221_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_9_gram222_run0 := by decide +kernel

private theorem box12112_9_gram222_run : box12112_9_gram221_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_9_gram222_run0 :=
  box12112_9_gram222_run0_eq

private def box12112_9_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram222_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram222_left : Option (Grid 12) := box12112_9_gram222_leftRows.map Grid.ofRows
private theorem box12112_9_gram222_left_eq : splitChild? row12112Orientation.signs box12112_9_gram222_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram222_left := by decide +kernel

private def box12112_9_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram222_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram222_right : Option (Grid 12) := box12112_9_gram222_rightRows.map Grid.ofRows
private theorem box12112_9_gram222_right_eq : splitChild? row12112Orientation.signs box12112_9_gram222_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram222_right := by decide +kernel

private theorem box12112_9_gram223_run : box12112_9_gram222_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram222_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram222_left

private def box12112_9_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram222_left 0 0 2 3 (34900285095996) false).map Grid.toRows)
private def box12112_9_gram223_left : Option (Grid 12) := box12112_9_gram223_leftRows.map Grid.ofRows
private theorem box12112_9_gram223_left_eq : splitChild? row12112Orientation.signs box12112_9_gram222_left 0 0 2 3 (34900285095996) false = box12112_9_gram223_left := by decide +kernel

private def box12112_9_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram222_left 0 0 2 3 (34900285095996) true).map Grid.toRows)
private def box12112_9_gram223_right : Option (Grid 12) := box12112_9_gram223_rightRows.map Grid.ofRows
private theorem box12112_9_gram223_right_eq : splitChild? row12112Orientation.signs box12112_9_gram222_left 0 0 2 3 (34900285095996) true = box12112_9_gram223_right := by decide +kernel

private def box12112_9_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram223_left.bind (run row12112Orientation.signs 32 0x42b34283b273b263426343b2b432648142814361843142314310b387429661946483b873b263b832843140314310b387b873b263b8324031b3879183b8739362b8324381b27676b39283b372936281329286b276768372838163863261322130))).map Grid.toRows)
private def box12112_9_gram224_run0 : Option (Grid 12) := box12112_9_gram224_run0Rows.map Grid.ofRows
private theorem box12112_9_gram224_run0_eq : (box12112_9_gram223_left.bind (run row12112Orientation.signs 32 0x42b34283b273b263426343b2b432648142814361843142314310b387429661946483b873b263b832843140314310b387b873b263b8324031b3879183b8739362b8324381b27676b39283b372936281329286b276768372838163863261322130)) = box12112_9_gram224_run0 := by decide +kernel

private def box12112_9_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram224_run0.bind (run row12112Orientation.signs 16 0x42b34283b273b263426343b2b432648142814361843142314310b38742966194))).map Grid.toRows)
private def box12112_9_gram224_run32 : Option (Grid 12) := box12112_9_gram224_run32Rows.map Grid.ofRows
private theorem box12112_9_gram224_run32_eq : (box12112_9_gram224_run0.bind (run row12112Orientation.signs 16 0x42b34283b273b263426343b2b432648142814361843142314310b38742966194)) = box12112_9_gram224_run32 := by decide +kernel

private theorem box12112_9_gram224_run : box12112_9_gram223_left.bind (run row12112Orientation.signs 48 0x42b34283b273b263426343b2b432648142814361843142314310b387429661946483b873b263b832843140314310b387b873b263b8324031b3879183b8739362b8324381b27676b39283b372936281329286b276768372838163863261322130) = box12112_9_gram224_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x42b34283b273b263426343b2b432648142814361843142314310b387429661946483b873b263b832843140314310b387b873b263b8324031b3879183b8739362b8324381b27676b39283b372936281329286b276768372838163863261322130 box12112_9_gram224_run0_eq (box12112_9_gram224_run32_eq)

def box12112_9_gram224 : Tree 12 := .close 48 0x42b34283b273b263426343b2b432648142814361843142314310b387429661946483b873b263b832843140314310b387b873b263b8324031b3879183b8739362b8324381b27676b39283b372936281329286b276768372838163863261322130
private theorem box12112_9_gram224_checked : box12112_9_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram223_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram224_run (by decide +kernel)

private def box12112_9_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram223_right.bind (run row12112Orientation.signs 11 0x63216194648040314381918286328132613260322130))).map Grid.toRows)
private def box12112_9_gram225_run0 : Option (Grid 12) := box12112_9_gram225_run0Rows.map Grid.ofRows
private theorem box12112_9_gram225_run0_eq : (box12112_9_gram223_right.bind (run row12112Orientation.signs 11 0x63216194648040314381918286328132613260322130)) = box12112_9_gram225_run0 := by decide +kernel

private theorem box12112_9_gram225_run : box12112_9_gram223_right.bind (run row12112Orientation.signs 11 0x63216194648040314381918286328132613260322130) = box12112_9_gram225_run0 :=
  box12112_9_gram225_run0_eq

def box12112_9_gram225 : Tree 12 := .close 11 0x63216194648040314381918286328132613260322130
private theorem box12112_9_gram225_checked : box12112_9_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram223_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram225_run (by decide +kernel)

def box12112_9_gram223 : Tree 12 := .split 0 0x0 2 3 (34900285095996) box12112_9_gram224 box12112_9_gram225
private theorem box12112_9_gram223_checked : box12112_9_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram222_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram223_run box12112_9_gram223_left_eq box12112_9_gram223_right_eq box12112_9_gram224_checked box12112_9_gram225_checked

private def box12112_9_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram222_right.bind (run row12112Orientation.signs 7 0xb873b376b2764285768372838632))).map Grid.toRows)
private def box12112_9_gram226_run0 : Option (Grid 12) := box12112_9_gram226_run0Rows.map Grid.ofRows
private theorem box12112_9_gram226_run0_eq : (box12112_9_gram222_right.bind (run row12112Orientation.signs 7 0xb873b376b2764285768372838632)) = box12112_9_gram226_run0 := by decide +kernel

private theorem box12112_9_gram226_run : box12112_9_gram222_right.bind (run row12112Orientation.signs 7 0xb873b376b2764285768372838632) = box12112_9_gram226_run0 :=
  box12112_9_gram226_run0_eq

private def box12112_9_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram226_run0 0 0 2 3 (34900285095996) false).map Grid.toRows)
private def box12112_9_gram226_left : Option (Grid 12) := box12112_9_gram226_leftRows.map Grid.ofRows
private theorem box12112_9_gram226_left_eq : splitChild? row12112Orientation.signs box12112_9_gram226_run0 0 0 2 3 (34900285095996) false = box12112_9_gram226_left := by decide +kernel

private def box12112_9_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram226_run0 0 0 2 3 (34900285095996) true).map Grid.toRows)
private def box12112_9_gram226_right : Option (Grid 12) := box12112_9_gram226_rightRows.map Grid.ofRows
private theorem box12112_9_gram226_right_eq : splitChild? row12112Orientation.signs box12112_9_gram226_run0 0 0 2 3 (34900285095996) true = box12112_9_gram226_right := by decide +kernel

private def box12112_9_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram226_left.bind (run row12112Orientation.signs 12 0x32b772b6b2767683b273863263b7b38776837283b8328632))).map Grid.toRows)
private def box12112_9_gram227_run0 : Option (Grid 12) := box12112_9_gram227_run0Rows.map Grid.ofRows
private theorem box12112_9_gram227_run0_eq : (box12112_9_gram226_left.bind (run row12112Orientation.signs 12 0x32b772b6b2767683b273863263b7b38776837283b8328632)) = box12112_9_gram227_run0 := by decide +kernel

private theorem box12112_9_gram227_run : box12112_9_gram226_left.bind (run row12112Orientation.signs 12 0x32b772b6b2767683b273863263b7b38776837283b8328632) = box12112_9_gram227_run0 :=
  box12112_9_gram227_run0_eq

def box12112_9_gram227 : Tree 12 := .close 12 0x32b772b6b2767683b273863263b7b38776837283b8328632
private theorem box12112_9_gram227_checked : box12112_9_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram226_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram227_run (by decide +kernel)

private def box12112_9_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram226_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130))).map Grid.toRows)
private def box12112_9_gram228_run0 : Option (Grid 12) := box12112_9_gram228_run0Rows.map Grid.ofRows
private theorem box12112_9_gram228_run0_eq : (box12112_9_gram226_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130)) = box12112_9_gram228_run0 := by decide +kernel

private theorem box12112_9_gram228_run : box12112_9_gram226_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130) = box12112_9_gram228_run0 :=
  box12112_9_gram228_run0_eq

def box12112_9_gram228 : Tree 12 := .close 10 0x8431432184604310421040314381813260322130
private theorem box12112_9_gram228_checked : box12112_9_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram226_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram228_run (by decide +kernel)

def box12112_9_gram226 : Tree 12 := .split 7 0xb873b376b2764285768372838632 2 3 (34900285095996) box12112_9_gram227 box12112_9_gram228
private theorem box12112_9_gram226_checked : box12112_9_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram222_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram226_run box12112_9_gram226_left_eq box12112_9_gram226_right_eq box12112_9_gram227_checked box12112_9_gram228_checked

def box12112_9_gram222 : Tree 12 := .split 3 0x6130b2636032 2 8 (-88640651402745) box12112_9_gram223 box12112_9_gram226
private theorem box12112_9_gram222_checked : box12112_9_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram221_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram222_run box12112_9_gram222_left_eq box12112_9_gram222_right_eq box12112_9_gram223_checked box12112_9_gram226_checked

private def box12112_9_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram221_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_9_gram229_run0 : Option (Grid 12) := box12112_9_gram229_run0Rows.map Grid.ofRows
private theorem box12112_9_gram229_run0_eq : (box12112_9_gram221_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_9_gram229_run0 := by decide +kernel

private theorem box12112_9_gram229_run : box12112_9_gram221_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_9_gram229_run0 :=
  box12112_9_gram229_run0_eq

private def box12112_9_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram229_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram229_left : Option (Grid 12) := box12112_9_gram229_leftRows.map Grid.ofRows
private theorem box12112_9_gram229_left_eq : splitChild? row12112Orientation.signs box12112_9_gram229_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram229_left := by decide +kernel

private def box12112_9_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram229_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram229_right : Option (Grid 12) := box12112_9_gram229_rightRows.map Grid.ofRows
private theorem box12112_9_gram229_right_eq : splitChild? row12112Orientation.signs box12112_9_gram229_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram229_right := by decide +kernel

private def box12112_9_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram229_left.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_9_gram230_run0 : Option (Grid 12) := box12112_9_gram230_run0Rows.map Grid.ofRows
private theorem box12112_9_gram230_run0_eq : (box12112_9_gram229_left.bind (run row12112Orientation.signs 1 0x9286)) = box12112_9_gram230_run0 := by decide +kernel

private theorem box12112_9_gram230_run : box12112_9_gram229_left.bind (run row12112Orientation.signs 1 0x9286) = box12112_9_gram230_run0 :=
  box12112_9_gram230_run0_eq

private def box12112_9_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram230_run0 0 0 2 3 (34900285095996) false).map Grid.toRows)
private def box12112_9_gram230_left : Option (Grid 12) := box12112_9_gram230_leftRows.map Grid.ofRows
private theorem box12112_9_gram230_left_eq : splitChild? row12112Orientation.signs box12112_9_gram230_run0 0 0 2 3 (34900285095996) false = box12112_9_gram230_left := by decide +kernel

private def box12112_9_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram230_run0 0 0 2 3 (34900285095996) true).map Grid.toRows)
private def box12112_9_gram230_right : Option (Grid 12) := box12112_9_gram230_rightRows.map Grid.ofRows
private theorem box12112_9_gram230_right_eq : splitChild? row12112Orientation.signs box12112_9_gram230_run0 0 0 2 3 (34900285095996) true = box12112_9_gram230_right := by decide +kernel

private def box12112_9_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram230_left.bind (run row12112Orientation.signs 12 0xb273b263b36263b77683b273b37263b7b276768372838632))).map Grid.toRows)
private def box12112_9_gram231_run0 : Option (Grid 12) := box12112_9_gram231_run0Rows.map Grid.ofRows
private theorem box12112_9_gram231_run0_eq : (box12112_9_gram230_left.bind (run row12112Orientation.signs 12 0xb273b263b36263b77683b273b37263b7b276768372838632)) = box12112_9_gram231_run0 := by decide +kernel

private theorem box12112_9_gram231_run : box12112_9_gram230_left.bind (run row12112Orientation.signs 12 0xb273b263b36263b77683b273b37263b7b276768372838632) = box12112_9_gram231_run0 :=
  box12112_9_gram231_run0_eq

def box12112_9_gram231 : Tree 12 := .close 12 0xb273b263b36263b77683b273b37263b7b276768372838632
private theorem box12112_9_gram231_checked : box12112_9_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram230_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram231_run (by decide +kernel)

private def box12112_9_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram230_right.bind (run row12112Orientation.signs 18 0x864184314321431042104296619440316480431040314381918281326132803260322130))).map Grid.toRows)
private def box12112_9_gram232_run0 : Option (Grid 12) := box12112_9_gram232_run0Rows.map Grid.ofRows
private theorem box12112_9_gram232_run0_eq : (box12112_9_gram230_right.bind (run row12112Orientation.signs 18 0x864184314321431042104296619440316480431040314381918281326132803260322130)) = box12112_9_gram232_run0 := by decide +kernel

private theorem box12112_9_gram232_run : box12112_9_gram230_right.bind (run row12112Orientation.signs 18 0x864184314321431042104296619440316480431040314381918281326132803260322130) = box12112_9_gram232_run0 :=
  box12112_9_gram232_run0_eq

def box12112_9_gram232 : Tree 12 := .close 18 0x864184314321431042104296619440316480431040314381918281326132803260322130
private theorem box12112_9_gram232_checked : box12112_9_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram230_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram232_run (by decide +kernel)

def box12112_9_gram230 : Tree 12 := .split 1 0x9286 2 3 (34900285095996) box12112_9_gram231 box12112_9_gram232
private theorem box12112_9_gram230_checked : box12112_9_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram230_run box12112_9_gram230_left_eq box12112_9_gram230_right_eq box12112_9_gram231_checked box12112_9_gram232_checked

private def box12112_9_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram229_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_9_gram233_run0 : Option (Grid 12) := box12112_9_gram233_run0Rows.map Grid.ofRows
private theorem box12112_9_gram233_run0_eq : (box12112_9_gram229_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_9_gram233_run0 := by decide +kernel

private theorem box12112_9_gram233_run : box12112_9_gram229_right.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_9_gram233_run0 :=
  box12112_9_gram233_run0_eq

def box12112_9_gram233 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_9_gram233_checked : box12112_9_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram233_run (by decide +kernel)

def box12112_9_gram229 : Tree 12 := .split 4 0x8632865265326130 2 8 (-88640651402745) box12112_9_gram230 box12112_9_gram233
private theorem box12112_9_gram229_checked : box12112_9_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram229_run box12112_9_gram229_left_eq box12112_9_gram229_right_eq box12112_9_gram230_checked box12112_9_gram233_checked

def box12112_9_gram221 : Tree 12 := .split 3 0x865265326032 3 6 (-59145494875108) box12112_9_gram222 box12112_9_gram229
private theorem box12112_9_gram221_checked : box12112_9_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram220_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram221_run box12112_9_gram221_left_eq box12112_9_gram221_right_eq box12112_9_gram222_checked box12112_9_gram229_checked

private theorem box12112_9_gram234_run : box12112_9_gram220_right.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram220_right :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram220_right

private def box12112_9_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram220_right 0 0 3 6 (-59145494875108) false).map Grid.toRows)
private def box12112_9_gram234_left : Option (Grid 12) := box12112_9_gram234_leftRows.map Grid.ofRows
private theorem box12112_9_gram234_left_eq : splitChild? row12112Orientation.signs box12112_9_gram220_right 0 0 3 6 (-59145494875108) false = box12112_9_gram234_left := by decide +kernel

private def box12112_9_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram220_right 0 0 3 6 (-59145494875108) true).map Grid.toRows)
private def box12112_9_gram234_right : Option (Grid 12) := box12112_9_gram234_rightRows.map Grid.ofRows
private theorem box12112_9_gram234_right_eq : splitChild? row12112Orientation.signs box12112_9_gram220_right 0 0 3 6 (-59145494875108) true = box12112_9_gram234_right := by decide +kernel

private def box12112_9_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram234_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_9_gram235_run0 : Option (Grid 12) := box12112_9_gram235_run0Rows.map Grid.ofRows
private theorem box12112_9_gram235_run0_eq : (box12112_9_gram234_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_9_gram235_run0 := by decide +kernel

private theorem box12112_9_gram235_run : box12112_9_gram234_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_9_gram235_run0 :=
  box12112_9_gram235_run0_eq

private def box12112_9_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram235_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram235_left : Option (Grid 12) := box12112_9_gram235_leftRows.map Grid.ofRows
private theorem box12112_9_gram235_left_eq : splitChild? row12112Orientation.signs box12112_9_gram235_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram235_left := by decide +kernel

private def box12112_9_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram235_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram235_right : Option (Grid 12) := box12112_9_gram235_rightRows.map Grid.ofRows
private theorem box12112_9_gram235_right_eq : splitChild? row12112Orientation.signs box12112_9_gram235_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram235_right := by decide +kernel

private def box12112_9_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram235_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_9_gram236_run0 : Option (Grid 12) := box12112_9_gram236_run0Rows.map Grid.ofRows
private theorem box12112_9_gram236_run0_eq : (box12112_9_gram235_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_9_gram236_run0 := by decide +kernel

private theorem box12112_9_gram236_run : box12112_9_gram235_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_9_gram236_run0 :=
  box12112_9_gram236_run0_eq

private def box12112_9_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram236_run0 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram236_left : Option (Grid 12) := box12112_9_gram236_leftRows.map Grid.ofRows
private theorem box12112_9_gram236_left_eq : splitChild? row12112Orientation.signs box12112_9_gram236_run0 0 0 2 3 (67812846007020) false = box12112_9_gram236_left := by decide +kernel

private def box12112_9_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram236_run0 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram236_right : Option (Grid 12) := box12112_9_gram236_rightRows.map Grid.ofRows
private theorem box12112_9_gram236_right_eq : splitChild? row12112Orientation.signs box12112_9_gram236_run0 0 0 2 3 (67812846007020) true = box12112_9_gram236_right := by decide +kernel

private def box12112_9_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram236_left.bind (run row12112Orientation.signs 13 0x8296865265989285956395629362653292717283538286322130))).map Grid.toRows)
private def box12112_9_gram237_run0 : Option (Grid 12) := box12112_9_gram237_run0Rows.map Grid.ofRows
private theorem box12112_9_gram237_run0_eq : (box12112_9_gram236_left.bind (run row12112Orientation.signs 13 0x8296865265989285956395629362653292717283538286322130)) = box12112_9_gram237_run0 := by decide +kernel

private theorem box12112_9_gram237_run : box12112_9_gram236_left.bind (run row12112Orientation.signs 13 0x8296865265989285956395629362653292717283538286322130) = box12112_9_gram237_run0 :=
  box12112_9_gram237_run0_eq

def box12112_9_gram237 : Tree 12 := .close 13 0x8296865265989285956395629362653292717283538286322130
private theorem box12112_9_gram237_checked : box12112_9_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram237_run (by decide +kernel)

private def box12112_9_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram236_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_9_gram238_run0 : Option (Grid 12) := box12112_9_gram238_run0Rows.map Grid.ofRows
private theorem box12112_9_gram238_run0_eq : (box12112_9_gram236_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_9_gram238_run0 := by decide +kernel

private theorem box12112_9_gram238_run : box12112_9_gram236_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_9_gram238_run0 :=
  box12112_9_gram238_run0_eq

def box12112_9_gram238 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_9_gram238_checked : box12112_9_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram238_run (by decide +kernel)

def box12112_9_gram236 : Tree 12 := .split 1 0x7283 2 3 (67812846007020) box12112_9_gram237 box12112_9_gram238
private theorem box12112_9_gram236_checked : box12112_9_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram235_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram236_run box12112_9_gram236_left_eq box12112_9_gram236_right_eq box12112_9_gram237_checked box12112_9_gram238_checked

private def box12112_9_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram235_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_9_gram239_run0 : Option (Grid 12) := box12112_9_gram239_run0Rows.map Grid.ofRows
private theorem box12112_9_gram239_run0_eq : (box12112_9_gram235_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_9_gram239_run0 := by decide +kernel

private theorem box12112_9_gram239_run : box12112_9_gram235_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_9_gram239_run0 :=
  box12112_9_gram239_run0_eq

private def box12112_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram239_run0 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram239_left : Option (Grid 12) := box12112_9_gram239_leftRows.map Grid.ofRows
private theorem box12112_9_gram239_left_eq : splitChild? row12112Orientation.signs box12112_9_gram239_run0 0 0 2 3 (67812846007020) false = box12112_9_gram239_left := by decide +kernel

private def box12112_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram239_run0 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram239_right : Option (Grid 12) := box12112_9_gram239_rightRows.map Grid.ofRows
private theorem box12112_9_gram239_right_eq : splitChild? row12112Orientation.signs box12112_9_gram239_run0 0 0 2 3 (67812846007020) true = box12112_9_gram239_right := by decide +kernel

private def box12112_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram239_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_9_gram240_run0 : Option (Grid 12) := box12112_9_gram240_run0Rows.map Grid.ofRows
private theorem box12112_9_gram240_run0_eq : (box12112_9_gram239_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130)) = box12112_9_gram240_run0 := by decide +kernel

private theorem box12112_9_gram240_run : box12112_9_gram239_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130) = box12112_9_gram240_run0 :=
  box12112_9_gram240_run0_eq

def box12112_9_gram240 : Tree 12 := .close 14 0x86428432428184314321431042104031863243818652653281322130
private theorem box12112_9_gram240_checked : box12112_9_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram239_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram240_run (by decide +kernel)

private def box12112_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram239_right.bind (run row12112Orientation.signs 9 0x956292717283538291828632653281322130))).map Grid.toRows)
private def box12112_9_gram241_run0 : Option (Grid 12) := box12112_9_gram241_run0Rows.map Grid.ofRows
private theorem box12112_9_gram241_run0_eq : (box12112_9_gram239_right.bind (run row12112Orientation.signs 9 0x956292717283538291828632653281322130)) = box12112_9_gram241_run0 := by decide +kernel

private theorem box12112_9_gram241_run : box12112_9_gram239_right.bind (run row12112Orientation.signs 9 0x956292717283538291828632653281322130) = box12112_9_gram241_run0 :=
  box12112_9_gram241_run0_eq

private def box12112_9_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram241_run0 0 0 3 6 (-71180974763666) false).map Grid.toRows)
private def box12112_9_gram241_left : Option (Grid 12) := box12112_9_gram241_leftRows.map Grid.ofRows
private theorem box12112_9_gram241_left_eq : splitChild? row12112Orientation.signs box12112_9_gram241_run0 0 0 3 6 (-71180974763666) false = box12112_9_gram241_left := by decide +kernel

private def box12112_9_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram241_run0 0 0 3 6 (-71180974763666) true).map Grid.toRows)
private def box12112_9_gram241_right : Option (Grid 12) := box12112_9_gram241_rightRows.map Grid.ofRows
private theorem box12112_9_gram241_right_eq : splitChild? row12112Orientation.signs box12112_9_gram241_run0 0 0 3 6 (-71180974763666) true = box12112_9_gram241_right := by decide +kernel

private def box12112_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram241_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_9_gram242_run0 : Option (Grid 12) := box12112_9_gram242_run0Rows.map Grid.ofRows
private theorem box12112_9_gram242_run0_eq : (box12112_9_gram241_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_9_gram242_run0 := by decide +kernel

private theorem box12112_9_gram242_run : box12112_9_gram241_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_9_gram242_run0 :=
  box12112_9_gram242_run0_eq

def box12112_9_gram242 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_9_gram242_checked : box12112_9_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram241_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram242_run (by decide +kernel)

private def box12112_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram241_right.bind (run row12112Orientation.signs 21 0x927676837283869286526598829692869285956393628632659882969286867395639263936276326532))).map Grid.toRows)
private def box12112_9_gram243_run0 : Option (Grid 12) := box12112_9_gram243_run0Rows.map Grid.ofRows
private theorem box12112_9_gram243_run0_eq : (box12112_9_gram241_right.bind (run row12112Orientation.signs 21 0x927676837283869286526598829692869285956393628632659882969286867395639263936276326532)) = box12112_9_gram243_run0 := by decide +kernel

private theorem box12112_9_gram243_run : box12112_9_gram241_right.bind (run row12112Orientation.signs 21 0x927676837283869286526598829692869285956393628632659882969286867395639263936276326532) = box12112_9_gram243_run0 :=
  box12112_9_gram243_run0_eq

def box12112_9_gram243 : Tree 12 := .close 21 0x927676837283869286526598829692869285956393628632659882969286867395639263936276326532
private theorem box12112_9_gram243_checked : box12112_9_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram243_run (by decide +kernel)

def box12112_9_gram241 : Tree 12 := .split 9 0x956292717283538291828632653281322130 3 6 (-71180974763666) box12112_9_gram242 box12112_9_gram243
private theorem box12112_9_gram241_checked : box12112_9_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram239_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram241_run box12112_9_gram241_left_eq box12112_9_gram241_right_eq box12112_9_gram242_checked box12112_9_gram243_checked

def box12112_9_gram239 : Tree 12 := .split 1 0x4285 2 3 (67812846007020) box12112_9_gram240 box12112_9_gram241
private theorem box12112_9_gram239_checked : box12112_9_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram235_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram239_run box12112_9_gram239_left_eq box12112_9_gram239_right_eq box12112_9_gram240_checked box12112_9_gram241_checked

def box12112_9_gram235 : Tree 12 := .split 1 0x7263 2 8 (-88640651402745) box12112_9_gram236 box12112_9_gram239
private theorem box12112_9_gram235_checked : box12112_9_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram234_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram235_run box12112_9_gram235_left_eq box12112_9_gram235_right_eq box12112_9_gram236_checked box12112_9_gram239_checked

private def box12112_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram234_right.bind (run row12112Orientation.signs 5 0x61305120506365326032))).map Grid.toRows)
private def box12112_9_gram244_run0 : Option (Grid 12) := box12112_9_gram244_run0Rows.map Grid.ofRows
private theorem box12112_9_gram244_run0_eq : (box12112_9_gram234_right.bind (run row12112Orientation.signs 5 0x61305120506365326032)) = box12112_9_gram244_run0 := by decide +kernel

private theorem box12112_9_gram244_run : box12112_9_gram234_right.bind (run row12112Orientation.signs 5 0x61305120506365326032) = box12112_9_gram244_run0 :=
  box12112_9_gram244_run0_eq

private def box12112_9_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram244_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram244_left : Option (Grid 12) := box12112_9_gram244_leftRows.map Grid.ofRows
private theorem box12112_9_gram244_left_eq : splitChild? row12112Orientation.signs box12112_9_gram244_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram244_left := by decide +kernel

private def box12112_9_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram244_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram244_right : Option (Grid 12) := box12112_9_gram244_rightRows.map Grid.ofRows
private theorem box12112_9_gram244_right_eq : splitChild? row12112Orientation.signs box12112_9_gram244_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram244_right := by decide +kernel

private theorem box12112_9_gram245_run : box12112_9_gram244_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram244_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram244_left

private def box12112_9_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram244_left 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram245_left : Option (Grid 12) := box12112_9_gram245_leftRows.map Grid.ofRows
private theorem box12112_9_gram245_left_eq : splitChild? row12112Orientation.signs box12112_9_gram244_left 0 0 2 3 (67812846007020) false = box12112_9_gram245_left := by decide +kernel

private def box12112_9_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram244_left 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram245_right : Option (Grid 12) := box12112_9_gram245_rightRows.map Grid.ofRows
private theorem box12112_9_gram245_right_eq : splitChild? row12112Orientation.signs box12112_9_gram244_left 0 0 2 3 (67812846007020) true = box12112_9_gram245_right := by decide +kernel

private def box12112_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram245_left.bind (run row12112Orientation.signs 8 0x9271b165728386526532813251322130))).map Grid.toRows)
private def box12112_9_gram246_run0 : Option (Grid 12) := box12112_9_gram246_run0Rows.map Grid.ofRows
private theorem box12112_9_gram246_run0_eq : (box12112_9_gram245_left.bind (run row12112Orientation.signs 8 0x9271b165728386526532813251322130)) = box12112_9_gram246_run0 := by decide +kernel

private theorem box12112_9_gram246_run : box12112_9_gram245_left.bind (run row12112Orientation.signs 8 0x9271b165728386526532813251322130) = box12112_9_gram246_run0 :=
  box12112_9_gram246_run0_eq

private def box12112_9_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram246_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram246_left : Option (Grid 12) := box12112_9_gram246_leftRows.map Grid.ofRows
private theorem box12112_9_gram246_left_eq : splitChild? row12112Orientation.signs box12112_9_gram246_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram246_left := by decide +kernel

private def box12112_9_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram246_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram246_right : Option (Grid 12) := box12112_9_gram246_rightRows.map Grid.ofRows
private theorem box12112_9_gram246_right_eq : splitChild? row12112Orientation.signs box12112_9_gram246_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram246_right := by decide +kernel

private def box12112_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram246_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_9_gram247_run0 : Option (Grid 12) := box12112_9_gram247_run0Rows.map Grid.ofRows
private theorem box12112_9_gram247_run0_eq : (box12112_9_gram246_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_9_gram247_run0 := by decide +kernel

private theorem box12112_9_gram247_run : box12112_9_gram246_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_9_gram247_run0 :=
  box12112_9_gram247_run0_eq

private def box12112_9_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram247_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram247_left : Option (Grid 12) := box12112_9_gram247_leftRows.map Grid.ofRows
private theorem box12112_9_gram247_left_eq : splitChild? row12112Orientation.signs box12112_9_gram247_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram247_left := by decide +kernel

private def box12112_9_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram247_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram247_right : Option (Grid 12) := box12112_9_gram247_rightRows.map Grid.ofRows
private theorem box12112_9_gram247_right_eq : splitChild? row12112Orientation.signs box12112_9_gram247_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram247_right := by decide +kernel

private def box12112_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram247_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632))).map Grid.toRows)
private def box12112_9_gram248_run0 : Option (Grid 12) := box12112_9_gram248_run0Rows.map Grid.ofRows
private theorem box12112_9_gram248_run0_eq : (box12112_9_gram247_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632)) = box12112_9_gram248_run0 := by decide +kernel

private theorem box12112_9_gram248_run : box12112_9_gram247_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632) = box12112_9_gram248_run0 :=
  box12112_9_gram248_run0_eq

def box12112_9_gram248 : Tree 12 := .close 7 0x8296928595639582658253828632
private theorem box12112_9_gram248_checked : box12112_9_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram247_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram248_run (by decide +kernel)

private def box12112_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram247_right.bind (run row12112Orientation.signs 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632))).map Grid.toRows)
private def box12112_9_gram249_run0 : Option (Grid 12) := box12112_9_gram249_run0Rows.map Grid.ofRows
private theorem box12112_9_gram249_run0_eq : (box12112_9_gram247_right.bind (run row12112Orientation.signs 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632)) = box12112_9_gram249_run0 := by decide +kernel

private theorem box12112_9_gram249_run : box12112_9_gram247_right.bind (run row12112Orientation.signs 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632) = box12112_9_gram249_run0 :=
  box12112_9_gram249_run0_eq

def box12112_9_gram249 : Tree 12 := .close 16 0x82969276928576b395639582b37293629286b27676837283b263658253828632
private theorem box12112_9_gram249_checked : box12112_9_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram247_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram249_run (by decide +kernel)

def box12112_9_gram247 : Tree 12 := .split 1 0x6532 2 8 (-100340092529788) box12112_9_gram248 box12112_9_gram249
private theorem box12112_9_gram247_checked : box12112_9_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram246_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram247_run box12112_9_gram247_left_eq box12112_9_gram247_right_eq box12112_9_gram248_checked box12112_9_gram249_checked

private def box12112_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram246_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b27676838632))).map Grid.toRows)
private def box12112_9_gram250_run0 : Option (Grid 12) := box12112_9_gram250_run0Rows.map Grid.ofRows
private theorem box12112_9_gram250_run0_eq : (box12112_9_gram246_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b27676838632)) = box12112_9_gram250_run0 := by decide +kernel

private theorem box12112_9_gram250_run : box12112_9_gram246_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b27676838632) = box12112_9_gram250_run0 :=
  box12112_9_gram250_run0_eq

private def box12112_9_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram250_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram250_left : Option (Grid 12) := box12112_9_gram250_leftRows.map Grid.ofRows
private theorem box12112_9_gram250_left_eq : splitChild? row12112Orientation.signs box12112_9_gram250_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram250_left := by decide +kernel

private def box12112_9_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram250_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram250_right : Option (Grid 12) := box12112_9_gram250_rightRows.map Grid.ofRows
private theorem box12112_9_gram250_right_eq : splitChild? row12112Orientation.signs box12112_9_gram250_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram250_right := by decide +kernel

private def box12112_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram250_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b5636582538291825182b37286328132))).map Grid.toRows)
private def box12112_9_gram251_run0 : Option (Grid 12) := box12112_9_gram251_run0Rows.map Grid.ofRows
private theorem box12112_9_gram251_run0_eq : (box12112_9_gram250_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b5636582538291825182b37286328132)) = box12112_9_gram251_run0 := by decide +kernel

private theorem box12112_9_gram251_run : box12112_9_gram250_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b5636582538291825182b37286328132) = box12112_9_gram251_run0 :=
  box12112_9_gram251_run0_eq

def box12112_9_gram251 : Tree 12 := .close 23 0xb1a5a194b563a1829182b372b1727132a2519286a8b5a1947283b873b863b5636582538291825182b37286328132
private theorem box12112_9_gram251_checked : box12112_9_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram250_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram251_run (by decide +kernel)

private def box12112_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram250_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563a1829182b132a251b3879286a8b5b873b863b563658253825182b372863281327281))).map Grid.toRows)
private def box12112_9_gram252_run0 : Option (Grid 12) := box12112_9_gram252_run0Rows.map Grid.ofRows
private theorem box12112_9_gram252_run0_eq : (box12112_9_gram250_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563a1829182b132a251b3879286a8b5b873b863b563658253825182b372863281327281)) = box12112_9_gram252_run0 := by decide +kernel

private theorem box12112_9_gram252_run : box12112_9_gram250_right.bind (run row12112Orientation.signs 20 0xb1a5a194b563a1829182b132a251b3879286a8b5b873b863b563658253825182b372863281327281) = box12112_9_gram252_run0 :=
  box12112_9_gram252_run0_eq

def box12112_9_gram252 : Tree 12 := .close 20 0xb1a5a194b563a1829182b132a251b3879286a8b5b873b863b563658253825182b372863281327281
private theorem box12112_9_gram252_checked : box12112_9_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram252_run (by decide +kernel)

def box12112_9_gram250 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b27676838632 2 8 (-100340092529788) box12112_9_gram251 box12112_9_gram252
private theorem box12112_9_gram250_checked : box12112_9_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram246_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram250_run box12112_9_gram250_left_eq box12112_9_gram250_right_eq box12112_9_gram251_checked box12112_9_gram252_checked

def box12112_9_gram246 : Tree 12 := .split 8 0x9271b165728386526532813251322130 3 6 (-47110014986550) box12112_9_gram247 box12112_9_gram250
private theorem box12112_9_gram246_checked : box12112_9_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram246_run box12112_9_gram246_left_eq box12112_9_gram246_right_eq box12112_9_gram247_checked box12112_9_gram250_checked

private def box12112_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram245_right.bind (run row12112Orientation.signs 6 0x956292717283726365322130))).map Grid.toRows)
private def box12112_9_gram253_run0 : Option (Grid 12) := box12112_9_gram253_run0Rows.map Grid.ofRows
private theorem box12112_9_gram253_run0_eq : (box12112_9_gram245_right.bind (run row12112Orientation.signs 6 0x956292717283726365322130)) = box12112_9_gram253_run0 := by decide +kernel

private theorem box12112_9_gram253_run : box12112_9_gram245_right.bind (run row12112Orientation.signs 6 0x956292717283726365322130) = box12112_9_gram253_run0 :=
  box12112_9_gram253_run0_eq

private def box12112_9_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram253_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram253_left : Option (Grid 12) := box12112_9_gram253_leftRows.map Grid.ofRows
private theorem box12112_9_gram253_left_eq : splitChild? row12112Orientation.signs box12112_9_gram253_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram253_left := by decide +kernel

private def box12112_9_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram253_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram253_right : Option (Grid 12) := box12112_9_gram253_rightRows.map Grid.ofRows
private theorem box12112_9_gram253_right_eq : splitChild? row12112Orientation.signs box12112_9_gram253_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram253_right := by decide +kernel

private def box12112_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram253_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_9_gram254_run0 : Option (Grid 12) := box12112_9_gram254_run0Rows.map Grid.ofRows
private theorem box12112_9_gram254_run0_eq : (box12112_9_gram253_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_9_gram254_run0 := by decide +kernel

private theorem box12112_9_gram254_run : box12112_9_gram253_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_9_gram254_run0 :=
  box12112_9_gram254_run0_eq

def box12112_9_gram254 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_9_gram254_checked : box12112_9_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram253_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram254_run (by decide +kernel)

private def box12112_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram253_right.bind (run row12112Orientation.signs 2 0x86737632))).map Grid.toRows)
private def box12112_9_gram255_run0 : Option (Grid 12) := box12112_9_gram255_run0Rows.map Grid.ofRows
private theorem box12112_9_gram255_run0_eq : (box12112_9_gram253_right.bind (run row12112Orientation.signs 2 0x86737632)) = box12112_9_gram255_run0 := by decide +kernel

private theorem box12112_9_gram255_run : box12112_9_gram253_right.bind (run row12112Orientation.signs 2 0x86737632) = box12112_9_gram255_run0 :=
  box12112_9_gram255_run0_eq

private def box12112_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram255_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram255_left : Option (Grid 12) := box12112_9_gram255_leftRows.map Grid.ofRows
private theorem box12112_9_gram255_left_eq : splitChild? row12112Orientation.signs box12112_9_gram255_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram255_left := by decide +kernel

private def box12112_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram255_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram255_right : Option (Grid 12) := box12112_9_gram255_rightRows.map Grid.ofRows
private theorem box12112_9_gram255_right_eq : splitChild? row12112Orientation.signs box12112_9_gram255_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram255_right := by decide +kernel

private def box12112_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram255_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632))).map Grid.toRows)
private def box12112_9_gram256_run0 : Option (Grid 12) := box12112_9_gram256_run0Rows.map Grid.ofRows
private theorem box12112_9_gram256_run0_eq : (box12112_9_gram255_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632)) = box12112_9_gram256_run0 := by decide +kernel

private theorem box12112_9_gram256_run : box12112_9_gram255_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632) = box12112_9_gram256_run0 :=
  box12112_9_gram256_run0_eq

def box12112_9_gram256 : Tree 12 := .close 7 0x8296928692859563658253828632
private theorem box12112_9_gram256_checked : box12112_9_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram255_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram256_run (by decide +kernel)

private def box12112_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram255_right.bind (run row12112Orientation.signs 11 0x63216198816386929271619892867183918286328132))).map Grid.toRows)
private def box12112_9_gram257_run0 : Option (Grid 12) := box12112_9_gram257_run0Rows.map Grid.ofRows
private theorem box12112_9_gram257_run0_eq : (box12112_9_gram255_right.bind (run row12112Orientation.signs 11 0x63216198816386929271619892867183918286328132)) = box12112_9_gram257_run0 := by decide +kernel

private theorem box12112_9_gram257_run : box12112_9_gram255_right.bind (run row12112Orientation.signs 11 0x63216198816386929271619892867183918286328132) = box12112_9_gram257_run0 :=
  box12112_9_gram257_run0_eq

def box12112_9_gram257 : Tree 12 := .close 11 0x63216198816386929271619892867183918286328132
private theorem box12112_9_gram257_checked : box12112_9_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram255_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram257_run (by decide +kernel)

def box12112_9_gram255 : Tree 12 := .split 2 0x86737632 2 8 (-100340092529788) box12112_9_gram256 box12112_9_gram257
private theorem box12112_9_gram255_checked : box12112_9_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram253_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram255_run box12112_9_gram255_left_eq box12112_9_gram255_right_eq box12112_9_gram256_checked box12112_9_gram257_checked

def box12112_9_gram253 : Tree 12 := .split 6 0x956292717283726365322130 3 6 (-47110014986550) box12112_9_gram254 box12112_9_gram255
private theorem box12112_9_gram253_checked : box12112_9_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram253_run box12112_9_gram253_left_eq box12112_9_gram253_right_eq box12112_9_gram254_checked box12112_9_gram255_checked

def box12112_9_gram245 : Tree 12 := .split 0 0x0 2 3 (67812846007020) box12112_9_gram246 box12112_9_gram253
private theorem box12112_9_gram245_checked : box12112_9_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram245_run box12112_9_gram245_left_eq box12112_9_gram245_right_eq box12112_9_gram246_checked box12112_9_gram253_checked

private def box12112_9_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram244_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_9_gram258_run0 : Option (Grid 12) := box12112_9_gram258_run0Rows.map Grid.ofRows
private theorem box12112_9_gram258_run0_eq : (box12112_9_gram244_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_9_gram258_run0 := by decide +kernel

private theorem box12112_9_gram258_run : box12112_9_gram244_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_9_gram258_run0 :=
  box12112_9_gram258_run0_eq

private def box12112_9_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram258_run0 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram258_left : Option (Grid 12) := box12112_9_gram258_leftRows.map Grid.ofRows
private theorem box12112_9_gram258_left_eq : splitChild? row12112Orientation.signs box12112_9_gram258_run0 0 0 2 3 (67812846007020) false = box12112_9_gram258_left := by decide +kernel

private def box12112_9_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram258_run0 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram258_right : Option (Grid 12) := box12112_9_gram258_rightRows.map Grid.ofRows
private theorem box12112_9_gram258_right_eq : splitChild? row12112Orientation.signs box12112_9_gram258_run0 0 0 2 3 (67812846007020) true = box12112_9_gram258_right := by decide +kernel

private def box12112_9_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram258_left.bind (run row12112Orientation.signs 11 0x86424281843143214310421040314381863281322130))).map Grid.toRows)
private def box12112_9_gram259_run0 : Option (Grid 12) := box12112_9_gram259_run0Rows.map Grid.ofRows
private theorem box12112_9_gram259_run0_eq : (box12112_9_gram258_left.bind (run row12112Orientation.signs 11 0x86424281843143214310421040314381863281322130)) = box12112_9_gram259_run0 := by decide +kernel

private theorem box12112_9_gram259_run : box12112_9_gram258_left.bind (run row12112Orientation.signs 11 0x86424281843143214310421040314381863281322130) = box12112_9_gram259_run0 :=
  box12112_9_gram259_run0_eq

def box12112_9_gram259 : Tree 12 := .close 11 0x86424281843143214310421040314381863281322130
private theorem box12112_9_gram259_checked : box12112_9_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram258_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram259_run (by decide +kernel)

private def box12112_9_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram258_right.bind (run row12112Orientation.signs 7 0x9271421072837183918281322130))).map Grid.toRows)
private def box12112_9_gram260_run0 : Option (Grid 12) := box12112_9_gram260_run0Rows.map Grid.ofRows
private theorem box12112_9_gram260_run0_eq : (box12112_9_gram258_right.bind (run row12112Orientation.signs 7 0x9271421072837183918281322130)) = box12112_9_gram260_run0 := by decide +kernel

private theorem box12112_9_gram260_run : box12112_9_gram258_right.bind (run row12112Orientation.signs 7 0x9271421072837183918281322130) = box12112_9_gram260_run0 :=
  box12112_9_gram260_run0_eq

private def box12112_9_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram260_run0 0 0 3 6 (-47110014986550) false).map Grid.toRows)
private def box12112_9_gram260_left : Option (Grid 12) := box12112_9_gram260_leftRows.map Grid.ofRows
private theorem box12112_9_gram260_left_eq : splitChild? row12112Orientation.signs box12112_9_gram260_run0 0 0 3 6 (-47110014986550) false = box12112_9_gram260_left := by decide +kernel

private def box12112_9_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram260_run0 0 0 3 6 (-47110014986550) true).map Grid.toRows)
private def box12112_9_gram260_right : Option (Grid 12) := box12112_9_gram260_rightRows.map Grid.ofRows
private theorem box12112_9_gram260_right_eq : splitChild? row12112Orientation.signs box12112_9_gram260_run0 0 0 3 6 (-47110014986550) true = box12112_9_gram260_right := by decide +kernel

private def box12112_9_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram260_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532))).map Grid.toRows)
private def box12112_9_gram261_run0 : Option (Grid 12) := box12112_9_gram261_run0Rows.map Grid.ofRows
private theorem box12112_9_gram261_run0_eq : (box12112_9_gram260_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532)) = box12112_9_gram261_run0 := by decide +kernel

private theorem box12112_9_gram261_run : box12112_9_gram260_left.bind (run row12112Orientation.signs 6 0x936292869263936286326532) = box12112_9_gram261_run0 :=
  box12112_9_gram261_run0_eq

private def box12112_9_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram261_run0 0 0 2 8 (-76941210275702) false).map Grid.toRows)
private def box12112_9_gram261_left : Option (Grid 12) := box12112_9_gram261_leftRows.map Grid.ofRows
private theorem box12112_9_gram261_left_eq : splitChild? row12112Orientation.signs box12112_9_gram261_run0 0 0 2 8 (-76941210275702) false = box12112_9_gram261_left := by decide +kernel

private def box12112_9_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram261_run0 0 0 2 8 (-76941210275702) true).map Grid.toRows)
private def box12112_9_gram261_right : Option (Grid 12) := box12112_9_gram261_rightRows.map Grid.ofRows
private theorem box12112_9_gram261_right_eq : splitChild? row12112Orientation.signs box12112_9_gram261_run0 0 0 2 8 (-76941210275702) true = box12112_9_gram261_right := by decide +kernel

private def box12112_9_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram261_left.bind (run row12112Orientation.signs 19 0x9865659395638692659295825382936286526598829695869286928595639582658253828632))).map Grid.toRows)
private def box12112_9_gram262_run0 : Option (Grid 12) := box12112_9_gram262_run0Rows.map Grid.ofRows
private theorem box12112_9_gram262_run0_eq : (box12112_9_gram261_left.bind (run row12112Orientation.signs 19 0x9865659395638692659295825382936286526598829695869286928595639582658253828632)) = box12112_9_gram262_run0 := by decide +kernel

private theorem box12112_9_gram262_run : box12112_9_gram261_left.bind (run row12112Orientation.signs 19 0x9865659395638692659295825382936286526598829695869286928595639582658253828632) = box12112_9_gram262_run0 :=
  box12112_9_gram262_run0_eq

def box12112_9_gram262 : Tree 12 := .close 19 0x9865659395638692659295825382936286526598829695869286928595639582658253828632
private theorem box12112_9_gram262_checked : box12112_9_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram261_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram262_run (by decide +kernel)

private def box12112_9_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram261_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_9_gram263_run0 : Option (Grid 12) := box12112_9_gram263_run0Rows.map Grid.ofRows
private theorem box12112_9_gram263_run0_eq : (box12112_9_gram261_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_9_gram263_run0 := by decide +kernel

private theorem box12112_9_gram263_run : box12112_9_gram261_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_9_gram263_run0 :=
  box12112_9_gram263_run0_eq

def box12112_9_gram263 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_9_gram263_checked : box12112_9_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram261_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram263_run (by decide +kernel)

def box12112_9_gram261 : Tree 12 := .split 6 0x936292869263936286326532 2 8 (-76941210275702) box12112_9_gram262 box12112_9_gram263
private theorem box12112_9_gram261_checked : box12112_9_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram260_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram261_run box12112_9_gram261_left_eq box12112_9_gram261_right_eq box12112_9_gram262_checked box12112_9_gram263_checked

private def box12112_9_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram260_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032))).map Grid.toRows)
private def box12112_9_gram264_run0 : Option (Grid 12) := box12112_9_gram264_run0Rows.map Grid.ofRows
private theorem box12112_9_gram264_run0_eq : (box12112_9_gram260_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032)) = box12112_9_gram264_run0 := by decide +kernel

private theorem box12112_9_gram264_run : box12112_9_gram260_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032) = box12112_9_gram264_run0 :=
  box12112_9_gram264_run0_eq

def box12112_9_gram264 : Tree 12 := .close 9 0x619491848461619464808063863261326032
private theorem box12112_9_gram264_checked : box12112_9_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram264_run (by decide +kernel)

def box12112_9_gram260 : Tree 12 := .split 7 0x9271421072837183918281322130 3 6 (-47110014986550) box12112_9_gram261 box12112_9_gram264
private theorem box12112_9_gram260_checked : box12112_9_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram258_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram260_run box12112_9_gram260_left_eq box12112_9_gram260_right_eq box12112_9_gram261_checked box12112_9_gram264_checked

def box12112_9_gram258 : Tree 12 := .split 2 0x42858652 2 3 (67812846007020) box12112_9_gram259 box12112_9_gram260
private theorem box12112_9_gram258_checked : box12112_9_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram258_run box12112_9_gram258_left_eq box12112_9_gram258_right_eq box12112_9_gram259_checked box12112_9_gram260_checked

def box12112_9_gram244 : Tree 12 := .split 5 0x61305120506365326032 2 8 (-88640651402745) box12112_9_gram245 box12112_9_gram258
private theorem box12112_9_gram244_checked : box12112_9_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram244_run box12112_9_gram244_left_eq box12112_9_gram244_right_eq box12112_9_gram245_checked box12112_9_gram258_checked

def box12112_9_gram234 : Tree 12 := .split 0 0x0 3 6 (-59145494875108) box12112_9_gram235 box12112_9_gram244
private theorem box12112_9_gram234_checked : box12112_9_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram220_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram234_run box12112_9_gram234_left_eq box12112_9_gram234_right_eq box12112_9_gram235_checked box12112_9_gram244_checked

def box12112_9_gram220 : Tree 12 := .split 0 0x0 2 3 (51356565551508) box12112_9_gram221 box12112_9_gram234
private theorem box12112_9_gram220_checked : box12112_9_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram219_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram220_run box12112_9_gram220_left_eq box12112_9_gram220_right_eq box12112_9_gram221_checked box12112_9_gram234_checked

private def box12112_9_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram219_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_9_gram265_run0 : Option (Grid 12) := box12112_9_gram265_run0Rows.map Grid.ofRows
private theorem box12112_9_gram265_run0_eq : (box12112_9_gram219_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_9_gram265_run0 := by decide +kernel

private theorem box12112_9_gram265_run : box12112_9_gram219_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_9_gram265_run0 :=
  box12112_9_gram265_run0_eq

private def box12112_9_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram265_run0 0 0 2 3 (51356565551508) false).map Grid.toRows)
private def box12112_9_gram265_left : Option (Grid 12) := box12112_9_gram265_leftRows.map Grid.ofRows
private theorem box12112_9_gram265_left_eq : splitChild? row12112Orientation.signs box12112_9_gram265_run0 0 0 2 3 (51356565551508) false = box12112_9_gram265_left := by decide +kernel

private def box12112_9_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram265_run0 0 0 2 3 (51356565551508) true).map Grid.toRows)
private def box12112_9_gram265_right : Option (Grid 12) := box12112_9_gram265_rightRows.map Grid.ofRows
private theorem box12112_9_gram265_right_eq : splitChild? row12112Orientation.signs box12112_9_gram265_run0 0 0 2 3 (51356565551508) true = box12112_9_gram265_right := by decide +kernel

private def box12112_9_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram265_left.bind (run row12112Orientation.signs 14 0x63b776836382863263b7768382636382863263b77683863286526532))).map Grid.toRows)
private def box12112_9_gram266_run0 : Option (Grid 12) := box12112_9_gram266_run0Rows.map Grid.ofRows
private theorem box12112_9_gram266_run0_eq : (box12112_9_gram265_left.bind (run row12112Orientation.signs 14 0x63b776836382863263b7768382636382863263b77683863286526532)) = box12112_9_gram266_run0 := by decide +kernel

private theorem box12112_9_gram266_run : box12112_9_gram265_left.bind (run row12112Orientation.signs 14 0x63b776836382863263b7768382636382863263b77683863286526532) = box12112_9_gram266_run0 :=
  box12112_9_gram266_run0_eq

def box12112_9_gram266 : Tree 12 := .close 14 0x63b776836382863263b7768382636382863263b77683863286526532
private theorem box12112_9_gram266_checked : box12112_9_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram266_run (by decide +kernel)

private def box12112_9_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram265_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_9_gram267_run0 : Option (Grid 12) := box12112_9_gram267_run0Rows.map Grid.ofRows
private theorem box12112_9_gram267_run0_eq : (box12112_9_gram265_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_9_gram267_run0 := by decide +kernel

private theorem box12112_9_gram267_run : box12112_9_gram265_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_9_gram267_run0 :=
  box12112_9_gram267_run0_eq

def box12112_9_gram267 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_9_gram267_checked : box12112_9_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram267_run (by decide +kernel)

def box12112_9_gram265 : Tree 12 := .split 1 0x4285 2 3 (51356565551508) box12112_9_gram266 box12112_9_gram267
private theorem box12112_9_gram265_checked : box12112_9_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram265_run box12112_9_gram265_left_eq box12112_9_gram265_right_eq box12112_9_gram266_checked box12112_9_gram267_checked

def box12112_9_gram219 : Tree 12 := .split 1 0x7263 2 8 (-65241769148658) box12112_9_gram220 box12112_9_gram265
theorem box12112_9_gram219_checked : box12112_9_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram218_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram219_run box12112_9_gram219_left_eq box12112_9_gram219_right_eq box12112_9_gram220_checked box12112_9_gram265_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
