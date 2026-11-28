module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10562_0_start : Option (Grid 12) := box10562_0_startRows.map Grid.ofRows
private theorem box10562_0_start_eq : (some (angleStart row10562Pattern row10562Cuts (203787883138514, 204157319045446))) = box10562_0_start := by decide +kernel

private def box10562_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_0_start.bind (run row10562Orientation.signs 20 0x4031438021304310a38785b687a3603240314380326043104031438065b885b6a083658260324031))).map Grid.toRows)
private def box10562_0_gram0_run0 : Option (Grid 12) := box10562_0_gram0_run0Rows.map Grid.ofRows
private theorem box10562_0_gram0_run0_eq : (box10562_0_start.bind (run row10562Orientation.signs 20 0x4031438021304310a38785b687a3603240314380326043104031438065b885b6a083658260324031)) = box10562_0_gram0_run0 := by decide +kernel

private theorem box10562_0_gram0_run : box10562_0_start.bind (run row10562Orientation.signs 20 0x4031438021304310a38785b687a3603240314380326043104031438065b885b6a083658260324031) = box10562_0_gram0_run0 :=
  box10562_0_gram0_run0_eq

private def box10562_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_0_gram0_run0 0 0 4 7 (-108883598559678) false).map Grid.toRows)
private def box10562_0_gram0_left : Option (Grid 12) := box10562_0_gram0_leftRows.map Grid.ofRows
private theorem box10562_0_gram0_left_eq : splitChild? row10562Orientation.signs box10562_0_gram0_run0 0 0 4 7 (-108883598559678) false = box10562_0_gram0_left := by decide +kernel

private def box10562_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_0_gram0_run0 0 0 4 7 (-108883598559678) true).map Grid.toRows)
private def box10562_0_gram0_right : Option (Grid 12) := box10562_0_gram0_rightRows.map Grid.ofRows
private theorem box10562_0_gram0_right_eq : splitChild? row10562Orientation.signs box10562_0_gram0_run0 0 0 4 7 (-108883598559678) true = box10562_0_gram0_right := by decide +kernel

private def box10562_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_0_gram0_left.bind (run row10562Orientation.signs 18 0x65b885b6431065b885b640314380431065b885b64031431065b885b640314380431065b8))).map Grid.toRows)
private def box10562_0_gram1_run0 : Option (Grid 12) := box10562_0_gram1_run0Rows.map Grid.ofRows
private theorem box10562_0_gram1_run0_eq : (box10562_0_gram0_left.bind (run row10562Orientation.signs 18 0x65b885b6431065b885b640314380431065b885b64031431065b885b640314380431065b8)) = box10562_0_gram1_run0 := by decide +kernel

private theorem box10562_0_gram1_run : box10562_0_gram0_left.bind (run row10562Orientation.signs 18 0x65b885b6431065b885b640314380431065b885b64031431065b885b640314380431065b8) = box10562_0_gram1_run0 :=
  box10562_0_gram1_run0_eq

private def box10562_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_0_gram1_run0 0 0 3 4 (87560090829175) false).map Grid.toRows)
private def box10562_0_gram1_left : Option (Grid 12) := box10562_0_gram1_leftRows.map Grid.ofRows
private theorem box10562_0_gram1_left_eq : splitChild? row10562Orientation.signs box10562_0_gram1_run0 0 0 3 4 (87560090829175) false = box10562_0_gram1_left := by decide +kernel

private def box10562_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_0_gram1_run0 0 0 3 4 (87560090829175) true).map Grid.toRows)
private def box10562_0_gram1_right : Option (Grid 12) := box10562_0_gram1_rightRows.map Grid.ofRows
private theorem box10562_0_gram1_right_eq : splitChild? row10562Orientation.signs box10562_0_gram1_run0 0 0 3 4 (87560090829175) true = box10562_0_gram1_right := by decide +kernel

private def box10562_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_0_gram1_left.bind (run row10562Orientation.signs 11 0x82312130321021833210218381433260608464834031))).map Grid.toRows)
private def box10562_0_gram2_run0 : Option (Grid 12) := box10562_0_gram2_run0Rows.map Grid.ofRows
private theorem box10562_0_gram2_run0_eq : (box10562_0_gram1_left.bind (run row10562Orientation.signs 11 0x82312130321021833210218381433260608464834031)) = box10562_0_gram2_run0 := by decide +kernel

private theorem box10562_0_gram2_run : box10562_0_gram1_left.bind (run row10562Orientation.signs 11 0x82312130321021833210218381433260608464834031) = box10562_0_gram2_run0 :=
  box10562_0_gram2_run0_eq

def box10562_0_gram2 : Tree 12 := .close 11 0x82312130321021833210218381433260608464834031
private theorem box10562_0_gram2_checked : box10562_0_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box10562_0_gram2_run (by decide +kernel)

private def box10562_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_0_gram1_right.bind (run row10562Orientation.signs 17 0x4082804242314031326042504310421080436043508250624031431085b660434031))).map Grid.toRows)
private def box10562_0_gram3_run0 : Option (Grid 12) := box10562_0_gram3_run0Rows.map Grid.ofRows
private theorem box10562_0_gram3_run0_eq : (box10562_0_gram1_right.bind (run row10562Orientation.signs 17 0x4082804242314031326042504310421080436043508250624031431085b660434031)) = box10562_0_gram3_run0 := by decide +kernel

private theorem box10562_0_gram3_run : box10562_0_gram1_right.bind (run row10562Orientation.signs 17 0x4082804242314031326042504310421080436043508250624031431085b660434031) = box10562_0_gram3_run0 :=
  box10562_0_gram3_run0_eq

def box10562_0_gram3 : Tree 12 := .close 17 0x4082804242314031326042504310421080436043508250624031431085b660434031
private theorem box10562_0_gram3_checked : box10562_0_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_0_gram3_run (by decide +kernel)

def box10562_0_gram1 : Tree 12 := .split 18 0x65b885b6431065b885b640314380431065b885b64031431065b885b640314380431065b8 3 4 (87560090829175) box10562_0_gram2 box10562_0_gram3
private theorem box10562_0_gram1_checked : box10562_0_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_0_gram1_run box10562_0_gram1_left_eq box10562_0_gram1_right_eq box10562_0_gram2_checked box10562_0_gram3_checked

private def box10562_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_0_gram0_right.bind (run row10562Orientation.signs 32 0x321032b882b6b265218365b2b3a22130321065b821a885b6b2a5a28565b281a2a280a14085ba65b8b2a5ba85a285a08240314380a280431085baba85a285a04140314380431085baa197a2b5ba85ba94a974403143804310))).map Grid.toRows)
private def box10562_0_gram4_run0 : Option (Grid 12) := box10562_0_gram4_run0Rows.map Grid.ofRows
private theorem box10562_0_gram4_run0_eq : (box10562_0_gram0_right.bind (run row10562Orientation.signs 32 0x321032b882b6b265218365b2b3a22130321065b821a885b6b2a5a28565b281a2a280a14085ba65b8b2a5ba85a285a08240314380a280431085baba85a285a04140314380431085baa197a2b5ba85ba94a974403143804310)) = box10562_0_gram4_run0 := by decide +kernel

private def box10562_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_0_gram4_run0.bind (run row10562Orientation.signs 12 0x321032b882b6b265218365b2b3a22130321065b821a885b6))).map Grid.toRows)
private def box10562_0_gram4_run32 : Option (Grid 12) := box10562_0_gram4_run32Rows.map Grid.ofRows
private theorem box10562_0_gram4_run32_eq : (box10562_0_gram4_run0.bind (run row10562Orientation.signs 12 0x321032b882b6b265218365b2b3a22130321065b821a885b6)) = box10562_0_gram4_run32 := by decide +kernel

private theorem box10562_0_gram4_run : box10562_0_gram0_right.bind (run row10562Orientation.signs 44 0x321032b882b6b265218365b2b3a22130321065b821a885b6b2a5a28565b281a2a280a14085ba65b8b2a5ba85a285a08240314380a280431085baba85a285a04140314380431085baa197a2b5ba85ba94a974403143804310) = box10562_0_gram4_run32 :=
  run_from_eq row10562Orientation.signs 32 12 0x321032b882b6b265218365b2b3a22130321065b821a885b6b2a5a28565b281a2a280a14085ba65b8b2a5ba85a285a08240314380a280431085baba85a285a04140314380431085baa197a2b5ba85ba94a974403143804310 box10562_0_gram4_run0_eq (box10562_0_gram4_run32_eq)

def box10562_0_gram4 : Tree 12 := .close 44 0x321032b882b6b265218365b2b3a22130321065b821a885b6b2a5a28565b281a2a280a14085ba65b8b2a5ba85a285a08240314380a280431085baba85a285a04140314380431085baa197a2b5ba85ba94a974403143804310
private theorem box10562_0_gram4_checked : box10562_0_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box10562_0_gram4_run (by decide +kernel)

def box10562_0_gram0 : Tree 12 := .split 20 0x4031438021304310a38785b687a3603240314380326043104031438065b885b6a083658260324031 4 7 (-108883598559678) box10562_0_gram1 box10562_0_gram4
private theorem box10562_0_gram0_checked : box10562_0_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_0_start = true :=
  Tree.checkToFrom_split_eq box10562_0_gram0_run box10562_0_gram0_left_eq box10562_0_gram0_right_eq box10562_0_gram1_checked box10562_0_gram4_checked

def box10562_0 : CoherenceTree 12 := .box box10562_0_gram0

theorem box10562_0_checked : box10562_0.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10562_0_gram0)
    box10562_0_start_eq box10562_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
