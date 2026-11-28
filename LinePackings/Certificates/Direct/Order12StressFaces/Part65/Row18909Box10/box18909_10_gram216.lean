module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box10.Bounds

/-! # Gram checks for row 18909 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_10_gram216_run : box18909_10_gram174_right.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram174_right :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram174_right

private def box18909_10_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram174_right 0 0 5 9 (98237588357326) false).map Grid.toRows)
private def box18909_10_gram216_left : Option (Grid 12) := box18909_10_gram216_leftRows.map Grid.ofRows
private theorem box18909_10_gram216_left_eq : splitChild? row18909Orientation.signs box18909_10_gram174_right 0 0 5 9 (98237588357326) false = box18909_10_gram216_left := by decide +kernel

private def box18909_10_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram174_right 0 0 5 9 (98237588357326) true).map Grid.toRows)
private def box18909_10_gram216_right : Option (Grid 12) := box18909_10_gram216_rightRows.map Grid.ofRows
private theorem box18909_10_gram216_right_eq : splitChild? row18909Orientation.signs box18909_10_gram174_right 0 0 5 9 (98237588357326) true = box18909_10_gram216_right := by decide +kernel

private theorem box18909_10_gram217_run : box18909_10_gram216_left.bind (run row18909Orientation.signs 0 0x0) = box18909_10_gram216_left :=
  run_from_zero row18909Orientation.signs 0 box18909_10_gram216_left

private def box18909_10_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram216_left 0 0 1 9 (54195819370557) false).map Grid.toRows)
private def box18909_10_gram217_left : Option (Grid 12) := box18909_10_gram217_leftRows.map Grid.ofRows
private theorem box18909_10_gram217_left_eq : splitChild? row18909Orientation.signs box18909_10_gram216_left 0 0 1 9 (54195819370557) false = box18909_10_gram217_left := by decide +kernel

private def box18909_10_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram216_left 0 0 1 9 (54195819370557) true).map Grid.toRows)
private def box18909_10_gram217_right : Option (Grid 12) := box18909_10_gram217_rightRows.map Grid.ofRows
private theorem box18909_10_gram217_right_eq : splitChild? row18909Orientation.signs box18909_10_gram216_left 0 0 1 9 (54195819370557) true = box18909_10_gram217_right := by decide +kernel

private def box18909_10_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram217_left.bind (run row18909Orientation.signs 19 0x2196619464936392619291526152329192519231932121306320321021936592329192519231))).map Grid.toRows)
private def box18909_10_gram218_run0 : Option (Grid 12) := box18909_10_gram218_run0Rows.map Grid.ofRows
private theorem box18909_10_gram218_run0_eq : (box18909_10_gram217_left.bind (run row18909Orientation.signs 19 0x2196619464936392619291526152329192519231932121306320321021936592329192519231)) = box18909_10_gram218_run0 := by decide +kernel

private theorem box18909_10_gram218_run : box18909_10_gram217_left.bind (run row18909Orientation.signs 19 0x2196619464936392619291526152329192519231932121306320321021936592329192519231) = box18909_10_gram218_run0 :=
  box18909_10_gram218_run0_eq

def box18909_10_gram218 : Tree 12 := .close 19 0x2196619464936392619291526152329192519231932121306320321021936592329192519231
private theorem box18909_10_gram218_checked : box18909_10_gram218.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram217_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram218_run (by decide +kernel)

private def box18909_10_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram217_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_10_gram219_run0 : Option (Grid 12) := box18909_10_gram219_run0Rows.map Grid.ofRows
private theorem box18909_10_gram219_run0_eq : (box18909_10_gram217_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_10_gram219_run0 := by decide +kernel

private theorem box18909_10_gram219_run : box18909_10_gram217_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_10_gram219_run0 :=
  box18909_10_gram219_run0_eq

private def box18909_10_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram219_run0 0 0 3 9 (-47336463770566) false).map Grid.toRows)
private def box18909_10_gram219_left : Option (Grid 12) := box18909_10_gram219_leftRows.map Grid.ofRows
private theorem box18909_10_gram219_left_eq : splitChild? row18909Orientation.signs box18909_10_gram219_run0 0 0 3 9 (-47336463770566) false = box18909_10_gram219_left := by decide +kernel

private def box18909_10_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram219_run0 0 0 3 9 (-47336463770566) true).map Grid.toRows)
private def box18909_10_gram219_right : Option (Grid 12) := box18909_10_gram219_rightRows.map Grid.ofRows
private theorem box18909_10_gram219_right_eq : splitChild? row18909Orientation.signs box18909_10_gram219_run0 0 0 3 9 (-47336463770566) true = box18909_10_gram219_right := by decide +kernel

private def box18909_10_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram219_left.bind (run row18909Orientation.signs 1 0x9031))).map Grid.toRows)
private def box18909_10_gram220_run0 : Option (Grid 12) := box18909_10_gram220_run0Rows.map Grid.ofRows
private theorem box18909_10_gram220_run0_eq : (box18909_10_gram219_left.bind (run row18909Orientation.signs 1 0x9031)) = box18909_10_gram220_run0 := by decide +kernel

private theorem box18909_10_gram220_run : box18909_10_gram219_left.bind (run row18909Orientation.signs 1 0x9031) = box18909_10_gram220_run0 :=
  box18909_10_gram220_run0_eq

private def box18909_10_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram220_run0 0 0 5 9 (81622267034057) false).map Grid.toRows)
private def box18909_10_gram220_left : Option (Grid 12) := box18909_10_gram220_leftRows.map Grid.ofRows
private theorem box18909_10_gram220_left_eq : splitChild? row18909Orientation.signs box18909_10_gram220_run0 0 0 5 9 (81622267034057) false = box18909_10_gram220_left := by decide +kernel

private def box18909_10_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram220_run0 0 0 5 9 (81622267034057) true).map Grid.toRows)
private def box18909_10_gram220_right : Option (Grid 12) := box18909_10_gram220_rightRows.map Grid.ofRows
private theorem box18909_10_gram220_right_eq : splitChild? row18909Orientation.signs box18909_10_gram220_run0 0 0 5 9 (81622267034057) true = box18909_10_gram220_right := by decide +kernel

private def box18909_10_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram220_left.bind (run row18909Orientation.signs 2 0x43959253))).map Grid.toRows)
private def box18909_10_gram221_run0 : Option (Grid 12) := box18909_10_gram221_run0Rows.map Grid.ofRows
private theorem box18909_10_gram221_run0_eq : (box18909_10_gram220_left.bind (run row18909Orientation.signs 2 0x43959253)) = box18909_10_gram221_run0 := by decide +kernel

private theorem box18909_10_gram221_run : box18909_10_gram220_left.bind (run row18909Orientation.signs 2 0x43959253) = box18909_10_gram221_run0 :=
  box18909_10_gram221_run0_eq

private def box18909_10_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram221_run0 0 0 1 9 (69090869623711) false).map Grid.toRows)
private def box18909_10_gram221_left : Option (Grid 12) := box18909_10_gram221_leftRows.map Grid.ofRows
private theorem box18909_10_gram221_left_eq : splitChild? row18909Orientation.signs box18909_10_gram221_run0 0 0 1 9 (69090869623711) false = box18909_10_gram221_left := by decide +kernel

private def box18909_10_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram221_run0 0 0 1 9 (69090869623711) true).map Grid.toRows)
private def box18909_10_gram221_right : Option (Grid 12) := box18909_10_gram221_rightRows.map Grid.ofRows
private theorem box18909_10_gram221_right_eq : splitChild? row18909Orientation.signs box18909_10_gram221_run0 0 0 1 9 (69090869623711) true = box18909_10_gram221_right := by decide +kernel

private def box18909_10_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram221_left.bind (run row18909Orientation.signs 12 0x429664936392925192314231639021303210215353914391))).map Grid.toRows)
private def box18909_10_gram222_run0 : Option (Grid 12) := box18909_10_gram222_run0Rows.map Grid.ofRows
private theorem box18909_10_gram222_run0_eq : (box18909_10_gram221_left.bind (run row18909Orientation.signs 12 0x429664936392925192314231639021303210215353914391)) = box18909_10_gram222_run0 := by decide +kernel

private theorem box18909_10_gram222_run : box18909_10_gram221_left.bind (run row18909Orientation.signs 12 0x429664936392925192314231639021303210215353914391) = box18909_10_gram222_run0 :=
  box18909_10_gram222_run0_eq

def box18909_10_gram222 : Tree 12 := .close 12 0x429664936392925192314231639021303210215353914391
private theorem box18909_10_gram222_checked : box18909_10_gram222.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram221_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram222_run (by decide +kernel)

private def box18909_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram221_right.bind (run row18909Orientation.signs 22 0x9165659461946453653263913210219661946493619363926390321092532153609254915391439190519031))).map Grid.toRows)
private def box18909_10_gram223_run0 : Option (Grid 12) := box18909_10_gram223_run0Rows.map Grid.ofRows
private theorem box18909_10_gram223_run0_eq : (box18909_10_gram221_right.bind (run row18909Orientation.signs 22 0x9165659461946453653263913210219661946493619363926390321092532153609254915391439190519031)) = box18909_10_gram223_run0 := by decide +kernel

private theorem box18909_10_gram223_run : box18909_10_gram221_right.bind (run row18909Orientation.signs 22 0x9165659461946453653263913210219661946493619363926390321092532153609254915391439190519031) = box18909_10_gram223_run0 :=
  box18909_10_gram223_run0_eq

def box18909_10_gram223 : Tree 12 := .close 22 0x9165659461946453653263913210219661946493619363926390321092532153609254915391439190519031
private theorem box18909_10_gram223_checked : box18909_10_gram223.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram221_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram223_run (by decide +kernel)

def box18909_10_gram221 : Tree 12 := .split 2 0x43959253 1 9 (69090869623711) box18909_10_gram222 box18909_10_gram223
private theorem box18909_10_gram221_checked : box18909_10_gram221.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram220_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram221_run box18909_10_gram221_left_eq box18909_10_gram221_right_eq box18909_10_gram222_checked box18909_10_gram223_checked

private def box18909_10_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram220_right.bind (run row18909Orientation.signs 17 0x60529051502121303210215321303210215321303210213032104395659321535391))).map Grid.toRows)
private def box18909_10_gram224_run0 : Option (Grid 12) := box18909_10_gram224_run0Rows.map Grid.ofRows
private theorem box18909_10_gram224_run0_eq : (box18909_10_gram220_right.bind (run row18909Orientation.signs 17 0x60529051502121303210215321303210215321303210213032104395659321535391)) = box18909_10_gram224_run0 := by decide +kernel

private theorem box18909_10_gram224_run : box18909_10_gram220_right.bind (run row18909Orientation.signs 17 0x60529051502121303210215321303210215321303210213032104395659321535391) = box18909_10_gram224_run0 :=
  box18909_10_gram224_run0_eq

private def box18909_10_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram224_run0 0 0 1 9 (69090869623711) false).map Grid.toRows)
private def box18909_10_gram224_left : Option (Grid 12) := box18909_10_gram224_leftRows.map Grid.ofRows
private theorem box18909_10_gram224_left_eq : splitChild? row18909Orientation.signs box18909_10_gram224_run0 0 0 1 9 (69090869623711) false = box18909_10_gram224_left := by decide +kernel

private def box18909_10_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram224_run0 0 0 1 9 (69090869623711) true).map Grid.toRows)
private def box18909_10_gram224_right : Option (Grid 12) := box18909_10_gram224_rightRows.map Grid.ofRows
private theorem box18909_10_gram224_right_eq : splitChild? row18909Orientation.signs box18909_10_gram224_run0 0 0 1 9 (69090869623711) true = box18909_10_gram224_right := by decide +kernel

private def box18909_10_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram224_left.bind (run row18909Orientation.signs 12 0x432121303210429664932153639253914391925192316390))).map Grid.toRows)
private def box18909_10_gram225_run0 : Option (Grid 12) := box18909_10_gram225_run0Rows.map Grid.ofRows
private theorem box18909_10_gram225_run0_eq : (box18909_10_gram224_left.bind (run row18909Orientation.signs 12 0x432121303210429664932153639253914391925192316390)) = box18909_10_gram225_run0 := by decide +kernel

private theorem box18909_10_gram225_run : box18909_10_gram224_left.bind (run row18909Orientation.signs 12 0x432121303210429664932153639253914391925192316390) = box18909_10_gram225_run0 :=
  box18909_10_gram225_run0_eq

def box18909_10_gram225 : Tree 12 := .close 12 0x432121303210429664932153639253914391925192316390
private theorem box18909_10_gram225_checked : box18909_10_gram225.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram224_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram225_run (by decide +kernel)

private def box18909_10_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram224_right.bind (run row18909Orientation.signs 25 0x4231213032104296219661946453925363926152653263919251639021303210619464939253215354915391439190516390))).map Grid.toRows)
private def box18909_10_gram226_run0 : Option (Grid 12) := box18909_10_gram226_run0Rows.map Grid.ofRows
private theorem box18909_10_gram226_run0_eq : (box18909_10_gram224_right.bind (run row18909Orientation.signs 25 0x4231213032104296219661946453925363926152653263919251639021303210619464939253215354915391439190516390)) = box18909_10_gram226_run0 := by decide +kernel

private theorem box18909_10_gram226_run : box18909_10_gram224_right.bind (run row18909Orientation.signs 25 0x4231213032104296219661946453925363926152653263919251639021303210619464939253215354915391439190516390) = box18909_10_gram226_run0 :=
  box18909_10_gram226_run0_eq

def box18909_10_gram226 : Tree 12 := .close 25 0x4231213032104296219661946453925363926152653263919251639021303210619464939253215354915391439190516390
private theorem box18909_10_gram226_checked : box18909_10_gram226.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram224_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram226_run (by decide +kernel)

def box18909_10_gram224 : Tree 12 := .split 17 0x60529051502121303210215321303210215321303210213032104395659321535391 1 9 (69090869623711) box18909_10_gram225 box18909_10_gram226
private theorem box18909_10_gram224_checked : box18909_10_gram224.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram220_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram224_run box18909_10_gram224_left_eq box18909_10_gram224_right_eq box18909_10_gram225_checked box18909_10_gram226_checked

def box18909_10_gram220 : Tree 12 := .split 1 0x9031 5 9 (81622267034057) box18909_10_gram221 box18909_10_gram224
private theorem box18909_10_gram220_checked : box18909_10_gram220.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram219_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram220_run box18909_10_gram220_left_eq box18909_10_gram220_right_eq box18909_10_gram221_checked box18909_10_gram224_checked

private def box18909_10_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram219_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619363924391923163902130321043952193925353919031))).map Grid.toRows)
private def box18909_10_gram227_run0 : Option (Grid 12) := box18909_10_gram227_run0Rows.map Grid.ofRows
private theorem box18909_10_gram227_run0_eq : (box18909_10_gram219_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619363924391923163902130321043952193925353919031)) = box18909_10_gram227_run0 := by decide +kernel

private theorem box18909_10_gram227_run : box18909_10_gram219_right.bind (run row18909Orientation.signs 19 0x4321213032104296219661946493619363924391923163902130321043952193925353919031) = box18909_10_gram227_run0 :=
  box18909_10_gram227_run0_eq

def box18909_10_gram227 : Tree 12 := .close 19 0x4321213032104296219661946493619363924391923163902130321043952193925353919031
private theorem box18909_10_gram227_checked : box18909_10_gram227.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram219_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram227_run (by decide +kernel)

def box18909_10_gram219 : Tree 12 := .split 2 0x54919051 3 9 (-47336463770566) box18909_10_gram220 box18909_10_gram227
private theorem box18909_10_gram219_checked : box18909_10_gram219.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram217_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram219_run box18909_10_gram219_left_eq box18909_10_gram219_right_eq box18909_10_gram220_checked box18909_10_gram227_checked

def box18909_10_gram217 : Tree 12 := .split 0 0x0 1 9 (54195819370557) box18909_10_gram218 box18909_10_gram219
private theorem box18909_10_gram217_checked : box18909_10_gram217.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram216_left = true :=
  Tree.checkToFrom_split_eq box18909_10_gram217_run box18909_10_gram217_left_eq box18909_10_gram217_right_eq box18909_10_gram218_checked box18909_10_gram219_checked

private def box18909_10_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram216_right.bind (run row18909Orientation.signs 32 0x21939251905192319031502121303210219360529132925150212130321021939132925121303210219391329251213032102193913290519231213032102193925372532130321021939253213032106593219375919251))).map Grid.toRows)
private def box18909_10_gram228_run0 : Option (Grid 12) := box18909_10_gram228_run0Rows.map Grid.ofRows
private theorem box18909_10_gram228_run0_eq : (box18909_10_gram216_right.bind (run row18909Orientation.signs 32 0x21939251905192319031502121303210219360529132925150212130321021939132925121303210219391329251213032102193913290519231213032102193925372532130321021939253213032106593219375919251)) = box18909_10_gram228_run0 := by decide +kernel

private def box18909_10_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram228_run0.bind (run row18909Orientation.signs 12 0x219392519051923190315021213032102193605291329251))).map Grid.toRows)
private def box18909_10_gram228_run32 : Option (Grid 12) := box18909_10_gram228_run32Rows.map Grid.ofRows
private theorem box18909_10_gram228_run32_eq : (box18909_10_gram228_run0.bind (run row18909Orientation.signs 12 0x219392519051923190315021213032102193605291329251)) = box18909_10_gram228_run32 := by decide +kernel

private theorem box18909_10_gram228_run : box18909_10_gram216_right.bind (run row18909Orientation.signs 44 0x21939251905192319031502121303210219360529132925150212130321021939132925121303210219391329251213032102193913290519231213032102193925372532130321021939253213032106593219375919251) = box18909_10_gram228_run32 :=
  run_from_eq row18909Orientation.signs 32 12 0x21939251905192319031502121303210219360529132925150212130321021939132925121303210219391329251213032102193913290519231213032102193925372532130321021939253213032106593219375919251 box18909_10_gram228_run0_eq (box18909_10_gram228_run32_eq)

private def box18909_10_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram228_run32 0 0 3 9 (-47336463770566) false).map Grid.toRows)
private def box18909_10_gram228_left : Option (Grid 12) := box18909_10_gram228_leftRows.map Grid.ofRows
private theorem box18909_10_gram228_left_eq : splitChild? row18909Orientation.signs box18909_10_gram228_run32 0 0 3 9 (-47336463770566) false = box18909_10_gram228_left := by decide +kernel

private def box18909_10_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_10_gram228_run32 0 0 3 9 (-47336463770566) true).map Grid.toRows)
private def box18909_10_gram228_right : Option (Grid 12) := box18909_10_gram228_rightRows.map Grid.ofRows
private theorem box18909_10_gram228_right_eq : splitChild? row18909Orientation.signs box18909_10_gram228_run32 0 0 3 9 (-47336463770566) true = box18909_10_gram228_right := by decide +kernel

private def box18909_10_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram228_left.bind (run row18909Orientation.signs 32 0x219442934392916291329261425192314321213032104296219661949132549164719251619461926472429664937293639291327691749143919251923142314380213032106194649321936392619291329251405192312130321021939132549192519231213032102193925361526532913221303210219392532130321076932193925363929231213032106395219392537291639021303210))).map Grid.toRows)
private def box18909_10_gram229_run0 : Option (Grid 12) := box18909_10_gram229_run0Rows.map Grid.ofRows
private theorem box18909_10_gram229_run0_eq : (box18909_10_gram228_left.bind (run row18909Orientation.signs 32 0x219442934392916291329261425192314321213032104296219661949132549164719251619461926472429664937293639291327691749143919251923142314380213032106194649321936392619291329251405192312130321021939132549192519231213032102193925361526532913221303210219392532130321076932193925363929231213032106395219392537291639021303210)) = box18909_10_gram229_run0 := by decide +kernel

private def box18909_10_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram229_run0.bind (run row18909Orientation.signs 32 0x2194429343929162913292614251923143212130321042962196619491325491647192516194619264724296649372936392913276917491439192519231423143802130321061946493219363926192913292514051923121303210))).map Grid.toRows)
private def box18909_10_gram229_run32 : Option (Grid 12) := box18909_10_gram229_run32Rows.map Grid.ofRows
private theorem box18909_10_gram229_run32_eq : (box18909_10_gram229_run0.bind (run row18909Orientation.signs 32 0x2194429343929162913292614251923143212130321042962196619491325491647192516194619264724296649372936392913276917491439192519231423143802130321061946493219363926192913292514051923121303210)) = box18909_10_gram229_run32 := by decide +kernel

private def box18909_10_gram229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram229_run32.bind (run row18909Orientation.signs 14 0x21944293439291629132926142519231432121303210429621966194))).map Grid.toRows)
private def box18909_10_gram229_run64 : Option (Grid 12) := box18909_10_gram229_run64Rows.map Grid.ofRows
private theorem box18909_10_gram229_run64_eq : (box18909_10_gram229_run32.bind (run row18909Orientation.signs 14 0x21944293439291629132926142519231432121303210429621966194)) = box18909_10_gram229_run64 := by decide +kernel

private theorem box18909_10_gram229_run : box18909_10_gram228_left.bind (run row18909Orientation.signs 78 0x219442934392916291329261425192314321213032104296219661949132549164719251619461926472429664937293639291327691749143919251923142314380213032106194649321936392619291329251405192312130321021939132549192519231213032102193925361526532913221303210219392532130321076932193925363929231213032106395219392537291639021303210) = box18909_10_gram229_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0x219442934392916291329261425192314321213032104296219661949132549164719251619461926472429664937293639291327691749143919251923142314380213032106194649321936392619291329251405192312130321021939132549192519231213032102193925361526532913221303210219392532130321076932193925363929231213032106395219392537291639021303210 box18909_10_gram229_run0_eq (run_from_eq row18909Orientation.signs 32 14 0x2194429343929162913292614251923143212130321042962196619491325491647192516194619264724296649372936392913276917491439192519231423143802130321061946493219363926192913292514051923121303210 box18909_10_gram229_run32_eq (box18909_10_gram229_run64_eq))

def box18909_10_gram229 : Tree 12 := .close 78 0x219442934392916291329261425192314321213032104296219661949132549164719251619461926472429664937293639291327691749143919251923142314380213032106194649321936392619291329251405192312130321021939132549192519231213032102193925361526532913221303210219392532130321076932193925363929231213032106395219392537291639021303210
private theorem box18909_10_gram229_checked : box18909_10_gram229.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram228_left = true :=
  Tree.checkToFrom_close_eq box18909_10_gram229_run (by decide +kernel)

private def box18909_10_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_10_gram228_right.bind (run row18909Orientation.signs 9 0x219592539532539132919251923121303210))).map Grid.toRows)
private def box18909_10_gram230_run0 : Option (Grid 12) := box18909_10_gram230_run0Rows.map Grid.ofRows
private theorem box18909_10_gram230_run0_eq : (box18909_10_gram228_right.bind (run row18909Orientation.signs 9 0x219592539532539132919251923121303210)) = box18909_10_gram230_run0 := by decide +kernel

private theorem box18909_10_gram230_run : box18909_10_gram228_right.bind (run row18909Orientation.signs 9 0x219592539532539132919251923121303210) = box18909_10_gram230_run0 :=
  box18909_10_gram230_run0_eq

def box18909_10_gram230 : Tree 12 := .close 9 0x219592539532539132919251923121303210
private theorem box18909_10_gram230_checked : box18909_10_gram230.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram228_right = true :=
  Tree.checkToFrom_close_eq box18909_10_gram230_run (by decide +kernel)

def box18909_10_gram228 : Tree 12 := .split 44 0x21939251905192319031502121303210219360529132925150212130321021939132925121303210219391329251213032102193913290519231213032102193925372532130321021939253213032106593219375919251 3 9 (-47336463770566) box18909_10_gram229 box18909_10_gram230
private theorem box18909_10_gram228_checked : box18909_10_gram228.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram216_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram228_run box18909_10_gram228_left_eq box18909_10_gram228_right_eq box18909_10_gram229_checked box18909_10_gram230_checked

def box18909_10_gram216 : Tree 12 := .split 0 0x0 5 9 (98237588357326) box18909_10_gram217 box18909_10_gram228
theorem box18909_10_gram216_checked : box18909_10_gram216.checkToFrom row18909Orientation.signs (fun _ => false) box18909_10_gram174_right = true :=
  Tree.checkToFrom_split_eq box18909_10_gram216_run box18909_10_gram216_left_eq box18909_10_gram216_right_eq box18909_10_gram217_checked box18909_10_gram228_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
