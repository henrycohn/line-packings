module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram107_right.bind (run row5620Orientation.signs 8 0x92412130321032969286218681949384428343818261326198419821813021304210321083969286218681948062829198418031932181308396917380628291803193218396819491739321))).map Grid.toRows)
private def box5620_13_gram153_run0 : Option (Grid 12) := box5620_13_gram153_run0Rows.map Grid.ofRows
private theorem box5620_13_gram153_run0_eq : (box5620_13_gram107_right.bind (run row5620Orientation.signs 8 0x92412130321032969286218681949384428343818261326198419821813021304210321083969286218681948062829198418031932181308396917380628291803193218396819491739321)) = box5620_13_gram153_run0 := by decide +kernel

private def box5620_13_gram153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram153_run0.bind (run row5620Orientation.signs 8 0x924121303210329692862186819493844283438182613261984198218130213042103210839692862186819480628291984180319321813083969173))).map Grid.toRows)
private def box5620_13_gram153_run8 : Option (Grid 12) := box5620_13_gram153_run8Rows.map Grid.ofRows
private theorem box5620_13_gram153_run8_eq : (box5620_13_gram153_run0.bind (run row5620Orientation.signs 8 0x924121303210329692862186819493844283438182613261984198218130213042103210839692862186819480628291984180319321813083969173)) = box5620_13_gram153_run8 := by decide +kernel

private def box5620_13_gram153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram153_run8.bind (run row5620Orientation.signs 8 0x9241213032103296928621868194938442834381826132619841982181302130421032108396928621868194))).map Grid.toRows)
private def box5620_13_gram153_run16 : Option (Grid 12) := box5620_13_gram153_run16Rows.map Grid.ofRows
private theorem box5620_13_gram153_run16_eq : (box5620_13_gram153_run8.bind (run row5620Orientation.signs 8 0x9241213032103296928621868194938442834381826132619841982181302130421032108396928621868194)) = box5620_13_gram153_run16 := by decide +kernel

private def box5620_13_gram153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram153_run16.bind (run row5620Orientation.signs 8 0x92412130321032969286218681949384428343818261326198419821))).map Grid.toRows)
private def box5620_13_gram153_run24 : Option (Grid 12) := box5620_13_gram153_run24Rows.map Grid.ofRows
private theorem box5620_13_gram153_run24_eq : (box5620_13_gram153_run16.bind (run row5620Orientation.signs 8 0x92412130321032969286218681949384428343818261326198419821)) = box5620_13_gram153_run24 := by decide +kernel

private def box5620_13_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram153_run24.bind (run row5620Orientation.signs 6 0x924121303210329692862186))).map Grid.toRows)
private def box5620_13_gram153_run32 : Option (Grid 12) := box5620_13_gram153_run32Rows.map Grid.ofRows
private theorem box5620_13_gram153_run32_eq : (box5620_13_gram153_run24.bind (run row5620Orientation.signs 6 0x924121303210329692862186)) = box5620_13_gram153_run32 := by decide +kernel

private theorem box5620_13_gram153_run : box5620_13_gram107_right.bind (run row5620Orientation.signs 38 0x92412130321032969286218681949384428343818261326198419821813021304210321083969286218681948062829198418031932181308396917380628291803193218396819491739321) = box5620_13_gram153_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x92412130321032969286218681949384428343818261326198419821813021304210321083969286218681948062829198418031932181308396917380628291803193218396819491739321 box5620_13_gram153_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x924121303210329692862186819493844283438182613261984198218130213042103210839692862186819480628291984180319321813083969173 box5620_13_gram153_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x9241213032103296928621868194938442834381826132619841982181302130421032108396928621868194 box5620_13_gram153_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x92412130321032969286218681949384428343818261326198419821 box5620_13_gram153_run24_eq (box5620_13_gram153_run32_eq))))

def box5620_13_gram153 : Tree 12 := .close 38 0x92412130321032969286218681949384428343818261326198419821813021304210321083969286218681948062829198418031932181308396917380628291803193218396819491739321
theorem box5620_13_gram153_checked : box5620_13_gram153.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram153_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
