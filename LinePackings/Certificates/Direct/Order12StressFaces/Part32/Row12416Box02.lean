module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12416Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12416 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12416_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12416Pattern row12416Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box12416_2_start : Option (Grid 12) := box12416_2_startRows.map Grid.ofRows
private theorem box12416_2_start_eq : (some (angleStart row12416Pattern row12416Cuts (206743370393976, 207482242207841))) = box12416_2_start := by decide +kernel

private def box12416_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_2_start.bind (run row12416Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b1722130b4a9ba643270b4a99253b5979375b18493547053))).map Grid.toRows)
private def box12416_2_gram0_run0 : Option (Grid 12) := box12416_2_gram0_run0Rows.map Grid.ofRows
private theorem box12416_2_gram0_run0_eq : (box12416_2_start.bind (run row12416Orientation.signs 32 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b1722130b4a9ba643270b4a99253b5979375b18493547053)) = box12416_2_gram0_run0 := by decide +kernel

private def box12416_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_2_gram0_run0.bind (run row12416Orientation.signs 4 0xb4a9ba94ba64b4a9))).map Grid.toRows)
private def box12416_2_gram0_run32 : Option (Grid 12) := box12416_2_gram0_run32Rows.map Grid.ofRows
private theorem box12416_2_gram0_run32_eq : (box12416_2_gram0_run0.bind (run row12416Orientation.signs 4 0xb4a9ba94ba64b4a9)) = box12416_2_gram0_run32 := by decide +kernel

private theorem box12416_2_gram0_run : box12416_2_start.bind (run row12416Orientation.signs 36 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b1722130b4a9ba643270b4a99253b5979375b18493547053) = box12416_2_gram0_run32 :=
  run_from_eq row12416Orientation.signs 32 4 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b1722130b4a9ba643270b4a99253b5979375b18493547053 box12416_2_gram0_run0_eq (box12416_2_gram0_run32_eq)

private def box12416_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_2_gram0_run32 0 0 1 5 (97877070885348) false).map Grid.toRows)
private def box12416_2_gram0_left : Option (Grid 12) := box12416_2_gram0_leftRows.map Grid.ofRows
private theorem box12416_2_gram0_left_eq : splitChild? row12416Orientation.signs box12416_2_gram0_run32 0 0 1 5 (97877070885348) false = box12416_2_gram0_left := by decide +kernel

private def box12416_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12416Orientation.signs box12416_2_gram0_run32 0 0 1 5 (97877070885348) true).map Grid.toRows)
private def box12416_2_gram0_right : Option (Grid 12) := box12416_2_gram0_rightRows.map Grid.ofRows
private theorem box12416_2_gram0_right_eq : splitChild? row12416Orientation.signs box12416_2_gram0_run32 0 0 1 5 (97877070885348) true = box12416_2_gram0_right := by decide +kernel

private def box12416_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_2_gram0_left.bind (run row12416Orientation.signs 28 0xb2a6a2858253ba71a571b27182712130321021b7b19791a4a154718381434381a5717183815381757153814351a4a571715351a49154a571))).map Grid.toRows)
private def box12416_2_gram1_run0 : Option (Grid 12) := box12416_2_gram1_run0Rows.map Grid.ofRows
private theorem box12416_2_gram1_run0_eq : (box12416_2_gram0_left.bind (run row12416Orientation.signs 28 0xb2a6a2858253ba71a571b27182712130321021b7b19791a4a154718381434381a5717183815381757153814351a4a571715351a49154a571)) = box12416_2_gram1_run0 := by decide +kernel

private theorem box12416_2_gram1_run : box12416_2_gram0_left.bind (run row12416Orientation.signs 28 0xb2a6a2858253ba71a571b27182712130321021b7b19791a4a154718381434381a5717183815381757153814351a4a571715351a49154a571) = box12416_2_gram1_run0 :=
  box12416_2_gram1_run0_eq

def box12416_2_gram1 : Tree 12 := .close 28 0xb2a6a2858253ba71a571b27182712130321021b7b19791a4a154718381434381a5717183815381757153814351a4a571715351a49154a571
private theorem box12416_2_gram1_checked : box12416_2_gram1.checkToFrom row12416Orientation.signs (fun _ => false) box12416_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box12416_2_gram1_run (by decide +kernel)

private def box12416_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_2_gram0_right.bind (run row12416Orientation.signs 32 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba719271432121303210b4a992b742b6b2857285ba94b1848253b1727132ba71425121303210b4a97285ba948253b1725132ba71b271827121303210b4a9ba94b184ba6481532153))).map Grid.toRows)
private def box12416_2_gram2_run0 : Option (Grid 12) := box12416_2_gram2_run0Rows.map Grid.ofRows
private theorem box12416_2_gram2_run0_eq : (box12416_2_gram0_right.bind (run row12416Orientation.signs 32 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba719271432121303210b4a992b742b6b2857285ba94b1848253b1727132ba71425121303210b4a97285ba948253b1725132ba71b271827121303210b4a9ba94b184ba6481532153)) = box12416_2_gram2_run0 := by decide +kernel

private def box12416_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_2_gram2_run0.bind (run row12416Orientation.signs 32 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba71927143212130))).map Grid.toRows)
private def box12416_2_gram2_run32 : Option (Grid 12) := box12416_2_gram2_run32Rows.map Grid.ofRows
private theorem box12416_2_gram2_run32_eq : (box12416_2_gram2_run0.bind (run row12416Orientation.signs 32 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba71927143212130)) = box12416_2_gram2_run32 := by decide +kernel

private def box12416_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12416_2_gram2_run32.bind (run row12416Orientation.signs 3 0x42a992b7a2b6))).map Grid.toRows)
private def box12416_2_gram2_run64 : Option (Grid 12) := box12416_2_gram2_run64Rows.map Grid.ofRows
private theorem box12416_2_gram2_run64_eq : (box12416_2_gram2_run32.bind (run row12416Orientation.signs 3 0x42a992b7a2b6)) = box12416_2_gram2_run64 := by decide +kernel

private theorem box12416_2_gram2_run : box12416_2_gram0_right.bind (run row12416Orientation.signs 67 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba719271432121303210b4a992b742b6b2857285ba94b1848253b1727132ba71425121303210b4a97285ba948253b1725132ba71b271827121303210b4a9ba94b184ba6481532153) = box12416_2_gram2_run64 :=
  run_from_eq row12416Orientation.signs 32 35 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba719271432121303210b4a992b742b6b2857285ba94b1848253b1727132ba71425121303210b4a97285ba948253b1725132ba71b271827121303210b4a9ba94b184ba6481532153 box12416_2_gram2_run0_eq (run_from_eq row12416Orientation.signs 32 3 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba71927143212130 box12416_2_gram2_run32_eq (box12416_2_gram2_run64_eq))

def box12416_2_gram2 : Tree 12 := .close 67 0x42a992b7a2b6b2a6728597a4ba94b264745382534253ba71b271a2719241432121303210b4a9b19742b67285ba94a194215482534253b172917274327132ba719271432121303210b4a992b742b6b2857285ba94b1848253b1727132ba71425121303210b4a97285ba948253b1725132ba71b271827121303210b4a9ba94b184ba6481532153
private theorem box12416_2_gram2_checked : box12416_2_gram2.checkToFrom row12416Orientation.signs (fun _ => false) box12416_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box12416_2_gram2_run (by decide +kernel)

def box12416_2_gram0 : Tree 12 := .split 36 0xb4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b4a9ba94ba64b1722130b4a9ba643270b4a99253b5979375b18493547053 1 5 (97877070885348) box12416_2_gram1 box12416_2_gram2
private theorem box12416_2_gram0_checked : box12416_2_gram0.checkToFrom row12416Orientation.signs (fun _ => false) box12416_2_start = true :=
  Tree.checkToFrom_split_eq box12416_2_gram0_run box12416_2_gram0_left_eq box12416_2_gram0_right_eq box12416_2_gram1_checked box12416_2_gram2_checked

def box12416_2 : CoherenceTree 12 := .box box12416_2_gram0

theorem box12416_2_checked : box12416_2.withAngles row12416Pattern row12416Orientation.signs row12416Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12416Pattern) (s := row12416Orientation.signs) (cuts := row12416Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box12416_2_gram0)
    box12416_2_start_eq box12416_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
