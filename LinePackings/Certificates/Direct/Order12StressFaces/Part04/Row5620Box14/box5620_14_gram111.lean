module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram45_right.bind (run row5620Orientation.signs 8 0x3210329692862186819498328261326198419321813021303210839621868194829198418130806282918031839681949321))).map Grid.toRows)
private def box5620_14_gram111_run0 : Option (Grid 12) := box5620_14_gram111_run0Rows.map Grid.ofRows
private theorem box5620_14_gram111_run0_eq : (box5620_14_gram45_right.bind (run row5620Orientation.signs 8 0x3210329692862186819498328261326198419321813021303210839621868194829198418130806282918031839681949321)) = box5620_14_gram111_run0 := by decide +kernel

private def box5620_14_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram111_run0.bind (run row5620Orientation.signs 8 0x32103296928621868194983282613261984193218130213032108396218681948291))).map Grid.toRows)
private def box5620_14_gram111_run8 : Option (Grid 12) := box5620_14_gram111_run8Rows.map Grid.ofRows
private theorem box5620_14_gram111_run8_eq : (box5620_14_gram111_run0.bind (run row5620Orientation.signs 8 0x32103296928621868194983282613261984193218130213032108396218681948291)) = box5620_14_gram111_run8 := by decide +kernel

private def box5620_14_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram111_run8.bind (run row5620Orientation.signs 8 0x321032969286218681949832826132619841))).map Grid.toRows)
private def box5620_14_gram111_run16 : Option (Grid 12) := box5620_14_gram111_run16Rows.map Grid.ofRows
private theorem box5620_14_gram111_run16_eq : (box5620_14_gram111_run8.bind (run row5620Orientation.signs 8 0x321032969286218681949832826132619841)) = box5620_14_gram111_run16 := by decide +kernel

private def box5620_14_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram111_run16.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_14_gram111_run24 : Option (Grid 12) := box5620_14_gram111_run24Rows.map Grid.ofRows
private theorem box5620_14_gram111_run24_eq : (box5620_14_gram111_run16.bind (run row5620Orientation.signs 1 0x3210)) = box5620_14_gram111_run24 := by decide +kernel

private theorem box5620_14_gram111_run : box5620_14_gram45_right.bind (run row5620Orientation.signs 25 0x3210329692862186819498328261326198419321813021303210839621868194829198418130806282918031839681949321) = box5620_14_gram111_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3210329692862186819498328261326198419321813021303210839621868194829198418130806282918031839681949321 box5620_14_gram111_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x32103296928621868194983282613261984193218130213032108396218681948291 box5620_14_gram111_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x321032969286218681949832826132619841 box5620_14_gram111_run16_eq (box5620_14_gram111_run24_eq)))

def box5620_14_gram111 : Tree 12 := .close 25 0x3210329692862186819498328261326198419321813021303210839621868194829198418130806282918031839681949321
theorem box5620_14_gram111_checked : box5620_14_gram111.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram111_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
