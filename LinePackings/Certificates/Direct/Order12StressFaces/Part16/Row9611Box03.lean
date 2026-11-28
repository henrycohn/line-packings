module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9611 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9611_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9611Pattern row9611Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box9611_3_start : Option (Grid 12) := box9611_3_startRows.map Grid.ofRows
private theorem box9611_3_start_eq : (some (angleStart row9611Pattern row9611Cuts (206004498580110, 206743370393976))) = box9611_3_start := by decide +kernel

private def box9611_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_3_start.bind (run row9611Orientation.signs 32 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263216361326321432121303210216381432130321021632130321021633240213043107431403132404310403143104031326043104031431096b8436140212140))).map Grid.toRows)
private def box9611_3_gram0_run0 : Option (Grid 12) := box9611_3_gram0_run0Rows.map Grid.ofRows
private theorem box9611_3_gram0_run0_eq : (box9611_3_start.bind (run row9611Orientation.signs 32 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263216361326321432121303210216381432130321021632130321021633240213043107431403132404310403143104031326043104031431096b8436140212140)) = box9611_3_gram0_run0 := by decide +kernel

private def box9611_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_3_gram0_run0.bind (run row9611Orientation.signs 32 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263))).map Grid.toRows)
private def box9611_3_gram0_run32 : Option (Grid 12) := box9611_3_gram0_run32Rows.map Grid.ofRows
private theorem box9611_3_gram0_run32_eq : (box9611_3_gram0_run0.bind (run row9611Orientation.signs 32 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263)) = box9611_3_gram0_run32 := by decide +kernel

private def box9611_3_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_3_gram0_run32.bind (run row9611Orientation.signs 9 0xb0869284a254915451839263726342632163))).map Grid.toRows)
private def box9611_3_gram0_run64 : Option (Grid 12) := box9611_3_gram0_run64Rows.map Grid.ofRows
private theorem box9611_3_gram0_run64_eq : (box9611_3_gram0_run32.bind (run row9611Orientation.signs 9 0xb0869284a254915451839263726342632163)) = box9611_3_gram0_run64 := by decide +kernel

private theorem box9611_3_gram0_run : box9611_3_start.bind (run row9611Orientation.signs 73 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263216361326321432121303210216381432130321021632130321021633240213043107431403132404310403143104031326043104031431096b8436140212140) = box9611_3_gram0_run64 :=
  run_from_eq row9611Orientation.signs 32 41 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263216361326321432121303210216381432130321021632130321021633240213043107431403132404310403143104031326043104031431096b8436140212140 box9611_3_gram0_run0_eq (run_from_eq row9611Orientation.signs 32 9 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263 box9611_3_gram0_run32_eq (box9611_3_gram0_run64_eq))

private def box9611_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_3_gram0_run64 0 0 1 9 (101593105159077) false).map Grid.toRows)
private def box9611_3_gram0_left : Option (Grid 12) := box9611_3_gram0_leftRows.map Grid.ofRows
private theorem box9611_3_gram0_left_eq : splitChild? row9611Orientation.signs box9611_3_gram0_run64 0 0 1 9 (101593105159077) false = box9611_3_gram0_left := by decide +kernel

private def box9611_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_3_gram0_run64 0 0 1 9 (101593105159077) true).map Grid.toRows)
private def box9611_3_gram0_right : Option (Grid 12) := box9611_3_gram0_rightRows.map Grid.ofRows
private theorem box9611_3_gram0_right_eq : splitChild? row9611Orientation.signs box9611_3_gram0_run64 0 0 1 9 (101593105159077) true = box9611_3_gram0_right := by decide +kernel

private def box9611_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_3_gram0_left.bind (run row9611Orientation.signs 22 0x9231924090b893b790b6b364b0644263b362974274326032436196419241723197214021b480b26021303210))).map Grid.toRows)
private def box9611_3_gram1_run0 : Option (Grid 12) := box9611_3_gram1_run0Rows.map Grid.ofRows
private theorem box9611_3_gram1_run0_eq : (box9611_3_gram0_left.bind (run row9611Orientation.signs 22 0x9231924090b893b790b6b364b0644263b362974274326032436196419241723197214021b480b26021303210)) = box9611_3_gram1_run0 := by decide +kernel

private theorem box9611_3_gram1_run : box9611_3_gram0_left.bind (run row9611Orientation.signs 22 0x9231924090b893b790b6b364b0644263b362974274326032436196419241723197214021b480b26021303210) = box9611_3_gram1_run0 :=
  box9611_3_gram1_run0_eq

def box9611_3_gram1 : Tree 12 := .close 22 0x9231924090b893b790b6b364b0644263b362974274326032436196419241723197214021b480b26021303210
private theorem box9611_3_gram1_checked : box9611_3_gram1.checkToFrom row9611Orientation.signs (fun _ => false) box9611_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box9611_3_gram1_run (by decide +kernel)

private def box9611_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_3_gram0_right.bind (run row9611Orientation.signs 32 0x90a5a0949063a0529042504292416031632140215480a450954021303210a0949364a254915442639063a452a05290425042613243619241632143214021548021303210))).map Grid.toRows)
private def box9611_3_gram2_run0 : Option (Grid 12) := box9611_3_gram2_run0Rows.map Grid.ofRows
private theorem box9611_3_gram2_run0_eq : (box9611_3_gram0_right.bind (run row9611Orientation.signs 32 0x90a5a0949063a0529042504292416031632140215480a450954021303210a0949364a254915442639063a452a05290425042613243619241632143214021548021303210)) = box9611_3_gram2_run0 := by decide +kernel

private def box9611_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_3_gram2_run0.bind (run row9611Orientation.signs 2 0x90a5a094))).map Grid.toRows)
private def box9611_3_gram2_run32 : Option (Grid 12) := box9611_3_gram2_run32Rows.map Grid.ofRows
private theorem box9611_3_gram2_run32_eq : (box9611_3_gram2_run0.bind (run row9611Orientation.signs 2 0x90a5a094)) = box9611_3_gram2_run32 := by decide +kernel

private theorem box9611_3_gram2_run : box9611_3_gram0_right.bind (run row9611Orientation.signs 34 0x90a5a0949063a0529042504292416031632140215480a450954021303210a0949364a254915442639063a452a05290425042613243619241632143214021548021303210) = box9611_3_gram2_run32 :=
  run_from_eq row9611Orientation.signs 32 2 0x90a5a0949063a0529042504292416031632140215480a450954021303210a0949364a254915442639063a452a05290425042613243619241632143214021548021303210 box9611_3_gram2_run0_eq (box9611_3_gram2_run32_eq)

def box9611_3_gram2 : Tree 12 := .close 34 0x90a5a0949063a0529042504292416031632140215480a450954021303210a0949364a254915442639063a452a05290425042613243619241632143214021548021303210
private theorem box9611_3_gram2_checked : box9611_3_gram2.checkToFrom row9611Orientation.signs (fun _ => false) box9611_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box9611_3_gram2_run (by decide +kernel)

def box9611_3_gram0 : Tree 12 := .split 73 0xb0869284a25491545183926372634263216380316031632143214021548021303210936481644263216353425042613243618231723163214321402121303210938481644263216363214321213032104263216361326321432121303210216381432130321021632130321021633240213043107431403132404310403143104031326043104031431096b8436140212140 1 9 (101593105159077) box9611_3_gram1 box9611_3_gram2
private theorem box9611_3_gram0_checked : box9611_3_gram0.checkToFrom row9611Orientation.signs (fun _ => false) box9611_3_start = true :=
  Tree.checkToFrom_split_eq box9611_3_gram0_run box9611_3_gram0_left_eq box9611_3_gram0_right_eq box9611_3_gram1_checked box9611_3_gram2_checked

def box9611_3 : CoherenceTree 12 := .box box9611_3_gram0

theorem box9611_3_checked : box9611_3.withAngles row9611Pattern row9611Orientation.signs row9611Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9611Pattern) (s := row9611Orientation.signs) (cuts := row9611Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box9611_3_gram0)
    box9611_3_start_eq box9611_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
