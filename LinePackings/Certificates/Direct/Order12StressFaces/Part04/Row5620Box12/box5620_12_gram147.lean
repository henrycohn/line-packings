module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram107_right.bind (run row5620Orientation.signs 8 0x321032969286218681948261984198219321813021303210928621868194806282919841803181308396917380628291803193218194))).map Grid.toRows)
private def box5620_12_gram147_run0 : Option (Grid 12) := box5620_12_gram147_run0Rows.map Grid.ofRows
private theorem box5620_12_gram147_run0_eq : (box5620_12_gram107_right.bind (run row5620Orientation.signs 8 0x321032969286218681948261984198219321813021303210928621868194806282919841803181308396917380628291803193218194)) = box5620_12_gram147_run0 := by decide +kernel

private def box5620_12_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram147_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819482619841982193218130213032109286218681948062829198418031))).map Grid.toRows)
private def box5620_12_gram147_run8 : Option (Grid 12) := box5620_12_gram147_run8Rows.map Grid.ofRows
private theorem box5620_12_gram147_run8_eq : (box5620_12_gram147_run0.bind (run row5620Orientation.signs 8 0x3210329692862186819482619841982193218130213032109286218681948062829198418031)) = box5620_12_gram147_run8 := by decide +kernel

private def box5620_12_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram147_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194826198419821932181302130))).map Grid.toRows)
private def box5620_12_gram147_run16 : Option (Grid 12) := box5620_12_gram147_run16Rows.map Grid.ofRows
private theorem box5620_12_gram147_run16_eq : (box5620_12_gram147_run8.bind (run row5620Orientation.signs 8 0x32103296928621868194826198419821932181302130)) = box5620_12_gram147_run16 := by decide +kernel

private def box5620_12_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram147_run16.bind (run row5620Orientation.signs 3 0x321032969286))).map Grid.toRows)
private def box5620_12_gram147_run24 : Option (Grid 12) := box5620_12_gram147_run24Rows.map Grid.ofRows
private theorem box5620_12_gram147_run24_eq : (box5620_12_gram147_run16.bind (run row5620Orientation.signs 3 0x321032969286)) = box5620_12_gram147_run24 := by decide +kernel

private theorem box5620_12_gram147_run : box5620_12_gram107_right.bind (run row5620Orientation.signs 27 0x321032969286218681948261984198219321813021303210928621868194806282919841803181308396917380628291803193218194) = box5620_12_gram147_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x321032969286218681948261984198219321813021303210928621868194806282919841803181308396917380628291803193218194 box5620_12_gram147_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x3210329692862186819482619841982193218130213032109286218681948062829198418031 box5620_12_gram147_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x32103296928621868194826198419821932181302130 box5620_12_gram147_run16_eq (box5620_12_gram147_run24_eq)))

def box5620_12_gram147 : Tree 12 := .close 27 0x321032969286218681948261984198219321813021303210928621868194806282919841803181308396917380628291803193218194
theorem box5620_12_gram147_checked : box5620_12_gram147.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram107_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram147_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
