module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11980 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11980_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11980Pattern row11980Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box11980_8_start : Option (Grid 12) := box11980_8_startRows.map Grid.ofRows
private theorem box11980_8_start_eq : (some (angleStart row11980Pattern row11980Cuts (206743370393976, 207482242207841))) = box11980_8_start := by decide +kernel

private def box11980_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_8_start.bind (run row11980Orientation.signs 32 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194b2639672b37291727632927161702130a7b692b6a9763276b2639672b37261727632703260329271213096b792b792b6b276327696b36173b263b37276323270))).map Grid.toRows)
private def box11980_8_gram0_run0 : Option (Grid 12) := box11980_8_gram0_run0Rows.map Grid.ofRows
private theorem box11980_8_gram0_run0_eq : (box11980_8_start.bind (run row11980Orientation.signs 32 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194b2639672b37291727632927161702130a7b692b6a9763276b2639672b37261727632703260329271213096b792b792b6b276327696b36173b263b37276323270)) = box11980_8_gram0_run0 := by decide +kernel

private def box11980_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_8_gram0_run0.bind (run row11980Orientation.signs 26 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194))).map Grid.toRows)
private def box11980_8_gram0_run32 : Option (Grid 12) := box11980_8_gram0_run32Rows.map Grid.ofRows
private theorem box11980_8_gram0_run32_eq : (box11980_8_gram0_run0.bind (run row11980Orientation.signs 26 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194)) = box11980_8_gram0_run32 := by decide +kernel

private theorem box11980_8_gram0_run : box11980_8_start.bind (run row11980Orientation.signs 58 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194b2639672b37291727632927161702130a7b692b6a9763276b2639672b37261727632703260329271213096b792b792b6b276327696b36173b263b37276323270) = box11980_8_gram0_run32 :=
  run_from_eq row11980Orientation.signs 32 26 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194b2639672b37291727632927161702130a7b692b6a9763276b2639672b37261727632703260329271213096b792b792b6b276327696b36173b263b37276323270 box11980_8_gram0_run0_eq (box11980_8_gram0_run32_eq)

private def box11980_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_8_gram0_run32 0 0 8 11 (-101587793935104) false).map Grid.toRows)
private def box11980_8_gram0_left : Option (Grid 12) := box11980_8_gram0_leftRows.map Grid.ofRows
private theorem box11980_8_gram0_left_eq : splitChild? row11980Orientation.signs box11980_8_gram0_run32 0 0 8 11 (-101587793935104) false = box11980_8_gram0_left := by decide +kernel

private def box11980_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11980Orientation.signs box11980_8_gram0_run32 0 0 8 11 (-101587793935104) true).map Grid.toRows)
private def box11980_8_gram0_right : Option (Grid 12) := box11980_8_gram0_rightRows.map Grid.ofRows
private theorem box11980_8_gram0_right_eq : splitChild? row11980Orientation.signs box11980_8_gram0_run32 0 0 8 11 (-101587793935104) true = box11980_8_gram0_right := by decide +kernel

private def box11980_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_8_gram0_left.bind (run row11980Orientation.signs 16 0x6198619781a691a4a194a18396729172a3b861a792b681a6b286a376a194a721))).map Grid.toRows)
private def box11980_8_gram1_run0 : Option (Grid 12) := box11980_8_gram1_run0Rows.map Grid.ofRows
private theorem box11980_8_gram1_run0_eq : (box11980_8_gram0_left.bind (run row11980Orientation.signs 16 0x6198619781a691a4a194a18396729172a3b861a792b681a6b286a376a194a721)) = box11980_8_gram1_run0 := by decide +kernel

private theorem box11980_8_gram1_run : box11980_8_gram0_left.bind (run row11980Orientation.signs 16 0x6198619781a691a4a194a18396729172a3b861a792b681a6b286a376a194a721) = box11980_8_gram1_run0 :=
  box11980_8_gram1_run0_eq

def box11980_8_gram1 : Tree 12 := .close 16 0x6198619781a691a4a194a18396729172a3b861a792b681a6b286a376a194a721
private theorem box11980_8_gram1_checked : box11980_8_gram1.checkToFrom row11980Orientation.signs (fun _ => false) box11980_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box11980_8_gram1_run (by decide +kernel)

private def box11980_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11980_8_gram0_right.bind (run row11980Orientation.signs 16 0x9186917691a461a3a18376a1a361619881a661a3a194a97696b8a3b8a376a721))).map Grid.toRows)
private def box11980_8_gram2_run0 : Option (Grid 12) := box11980_8_gram2_run0Rows.map Grid.ofRows
private theorem box11980_8_gram2_run0_eq : (box11980_8_gram0_right.bind (run row11980Orientation.signs 16 0x9186917691a461a3a18376a1a361619881a661a3a194a97696b8a3b8a376a721)) = box11980_8_gram2_run0 := by decide +kernel

private theorem box11980_8_gram2_run : box11980_8_gram0_right.bind (run row11980Orientation.signs 16 0x9186917691a461a3a18376a1a361619881a661a3a194a97696b8a3b8a376a721) = box11980_8_gram2_run0 :=
  box11980_8_gram2_run0_eq

def box11980_8_gram2 : Tree 12 := .close 16 0x9186917691a461a3a18376a1a361619881a661a3a194a97696b8a3b8a376a721
private theorem box11980_8_gram2_checked : box11980_8_gram2.checkToFrom row11980Orientation.signs (fun _ => false) box11980_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11980_8_gram2_run (by decide +kernel)

def box11980_8_gram0 : Tree 12 := .split 58 0x61a782a6a976a194b8a3a271a721a976a1948163917276329271a721213096b7a3b761a7a3b692b6a976b376b276a2763276a194b2639672b37291727632927161702130a7b692b6a9763276b2639672b37261727632703260329271213096b792b792b6b276327696b36173b263b37276323270 8 11 (-101587793935104) box11980_8_gram1 box11980_8_gram2
private theorem box11980_8_gram0_checked : box11980_8_gram0.checkToFrom row11980Orientation.signs (fun _ => false) box11980_8_start = true :=
  Tree.checkToFrom_split_eq box11980_8_gram0_run box11980_8_gram0_left_eq box11980_8_gram0_right_eq box11980_8_gram1_checked box11980_8_gram2_checked

def box11980_8 : CoherenceTree 12 := .box box11980_8_gram0

theorem box11980_8_checked : box11980_8.withAngles row11980Pattern row11980Orientation.signs row11980Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11980Pattern) (s := row11980Orientation.signs) (cuts := row11980Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box11980_8_gram0)
    box11980_8_start_eq box11980_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
