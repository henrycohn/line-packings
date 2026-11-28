module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row10732Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10732 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10732_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10732Pattern row10732Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10732_0_start : Option (Grid 12) := box10732_0_startRows.map Grid.ofRows
private theorem box10732_0_start_eq : (some (angleStart row10732Pattern row10732Cuts (203787883138514, 204157319045446))) = box10732_0_start := by decide +kernel

private def box10732_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_0_start.bind (run row10732Orientation.signs 31 0xa59850429271213032104398429693849271425140316480854021303210439893844031213032104398938443985197a986519493844391a04121303210))).map Grid.toRows)
private def box10732_0_gram0_run0 : Option (Grid 12) := box10732_0_gram0_run0Rows.map Grid.ofRows
private theorem box10732_0_gram0_run0_eq : (box10732_0_start.bind (run row10732Orientation.signs 31 0xa59850429271213032104398429693849271425140316480854021303210439893844031213032104398938443985197a986519493844391a04121303210)) = box10732_0_gram0_run0 := by decide +kernel

private theorem box10732_0_gram0_run : box10732_0_start.bind (run row10732Orientation.signs 31 0xa59850429271213032104398429693849271425140316480854021303210439893844031213032104398938443985197a986519493844391a04121303210) = box10732_0_gram0_run0 :=
  box10732_0_gram0_run0_eq

private def box10732_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_0_gram0_run0 0 0 5 10 (100884516924050) false).map Grid.toRows)
private def box10732_0_gram0_left : Option (Grid 12) := box10732_0_gram0_leftRows.map Grid.ofRows
private theorem box10732_0_gram0_left_eq : splitChild? row10732Orientation.signs box10732_0_gram0_run0 0 0 5 10 (100884516924050) false = box10732_0_gram0_left := by decide +kernel

private def box10732_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10732Orientation.signs box10732_0_gram0_run0 0 0 5 10 (100884516924050) true).map Grid.toRows)
private def box10732_0_gram0_right : Option (Grid 12) := box10732_0_gram0_rightRows.map Grid.ofRows
private theorem box10732_0_gram0_right_eq : splitChild? row10732Orientation.signs box10732_0_gram0_run0 0 0 5 10 (100884516924050) true = box10732_0_gram0_right := by decide +kernel

private def box10732_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_0_gram0_left.bind (run row10732Orientation.signs 13 0x826060a880a6a08660a2a08282a582958540a054a042504242a5))).map Grid.toRows)
private def box10732_0_gram1_run0 : Option (Grid 12) := box10732_0_gram1_run0Rows.map Grid.ofRows
private theorem box10732_0_gram1_run0_eq : (box10732_0_gram0_left.bind (run row10732Orientation.signs 13 0x826060a880a6a08660a2a08282a582958540a054a042504242a5)) = box10732_0_gram1_run0 := by decide +kernel

private theorem box10732_0_gram1_run : box10732_0_gram0_left.bind (run row10732Orientation.signs 13 0x826060a880a6a08660a2a08282a582958540a054a042504242a5) = box10732_0_gram1_run0 :=
  box10732_0_gram1_run0_eq

def box10732_0_gram1 : Tree 12 := .close 13 0x826060a880a6a08660a2a08282a582958540a054a042504242a5
private theorem box10732_0_gram1_checked : box10732_0_gram1.checkToFrom row10732Orientation.signs (fun _ => false) box10732_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box10732_0_gram1_run (by decide +kernel)

private def box10732_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10732_0_gram0_right.bind (run row10732Orientation.signs 32 0x4082806282a042a0a28060a8a0868254605480a2a04250428241a0414031854054ba65a84398a1974296a2b564a542a58295a7659384a9548143504240318540))).map Grid.toRows)
private def box10732_0_gram2_run0 : Option (Grid 12) := box10732_0_gram2_run0Rows.map Grid.ofRows
private theorem box10732_0_gram2_run0_eq : (box10732_0_gram0_right.bind (run row10732Orientation.signs 32 0x4082806282a042a0a28060a8a0868254605480a2a04250428241a0414031854054ba65a84398a1974296a2b564a542a58295a7659384a9548143504240318540)) = box10732_0_gram2_run0 := by decide +kernel

private theorem box10732_0_gram2_run : box10732_0_gram0_right.bind (run row10732Orientation.signs 32 0x4082806282a042a0a28060a8a0868254605480a2a04250428241a0414031854054ba65a84398a1974296a2b564a542a58295a7659384a9548143504240318540) = box10732_0_gram2_run0 :=
  box10732_0_gram2_run0_eq

def box10732_0_gram2 : Tree 12 := .close 32 0x4082806282a042a0a28060a8a0868254605480a2a04250428241a0414031854054ba65a84398a1974296a2b564a542a58295a7659384a9548143504240318540
private theorem box10732_0_gram2_checked : box10732_0_gram2.checkToFrom row10732Orientation.signs (fun _ => false) box10732_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box10732_0_gram2_run (by decide +kernel)

def box10732_0_gram0 : Tree 12 := .split 31 0xa59850429271213032104398429693849271425140316480854021303210439893844031213032104398938443985197a986519493844391a04121303210 5 10 (100884516924050) box10732_0_gram1 box10732_0_gram2
private theorem box10732_0_gram0_checked : box10732_0_gram0.checkToFrom row10732Orientation.signs (fun _ => false) box10732_0_start = true :=
  Tree.checkToFrom_split_eq box10732_0_gram0_run box10732_0_gram0_left_eq box10732_0_gram0_right_eq box10732_0_gram1_checked box10732_0_gram2_checked

def box10732_0 : CoherenceTree 12 := .box box10732_0_gram0

theorem box10732_0_checked : box10732_0.withAngles row10732Pattern row10732Orientation.signs row10732Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10732Pattern) (s := row10732Orientation.signs) (cuts := row10732Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10732_0_gram0)
    box10732_0_start_eq box10732_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
