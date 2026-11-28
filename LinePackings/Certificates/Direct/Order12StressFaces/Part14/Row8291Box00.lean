module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box8291_0_start : Option (Grid 12) := box8291_0_startRows.map Grid.ofRows
private theorem box8291_0_start_eq : (some (angleStart row8291Pattern row8291Cuts (203787883138514, 204157319045446))) = box8291_0_start := by decide +kernel

private def box8291_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_start.bind (run row8291Orientation.signs 14 0x321071434021214087a9b4a854a892a682a6729651a4a8648341a041))).map Grid.toRows)
private def box8291_0_gram0_run0 : Option (Grid 12) := box8291_0_gram0_run0Rows.map Grid.ofRows
private theorem box8291_0_gram0_run0_eq : (box8291_0_start.bind (run row8291Orientation.signs 14 0x321071434021214087a9b4a854a892a682a6729651a4a8648341a041)) = box8291_0_gram0_run0 := by decide +kernel

private theorem box8291_0_gram0_run : box8291_0_start.bind (run row8291Orientation.signs 14 0x321071434021214087a9b4a854a892a682a6729651a4a8648341a041) = box8291_0_gram0_run0 :=
  box8291_0_gram0_run0_eq

private def box8291_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram0_run0 0 0 0 6 (108883598559678) false).map Grid.toRows)
private def box8291_0_gram0_left : Option (Grid 12) := box8291_0_gram0_leftRows.map Grid.ofRows
private theorem box8291_0_gram0_left_eq : splitChild? row8291Orientation.signs box8291_0_gram0_run0 0 0 0 6 (108883598559678) false = box8291_0_gram0_left := by decide +kernel

private def box8291_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram0_run0 0 0 0 6 (108883598559678) true).map Grid.toRows)
private def box8291_0_gram0_right : Option (Grid 12) := box8291_0_gram0_rightRows.map Grid.ofRows
private theorem box8291_0_gram0_right_eq : splitChild? row8291Orientation.signs box8291_0_gram0_run0 0 0 0 6 (108883598559678) true = box8291_0_gram0_right := by decide +kernel

private theorem box8291_0_gram1_run : box8291_0_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_0_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_0_gram0_left

private def box8291_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram0_left 0 0 0 4 (76557402444852) false).map Grid.toRows)
private def box8291_0_gram1_left : Option (Grid 12) := box8291_0_gram1_leftRows.map Grid.ofRows
private theorem box8291_0_gram1_left_eq : splitChild? row8291Orientation.signs box8291_0_gram0_left 0 0 0 4 (76557402444852) false = box8291_0_gram1_left := by decide +kernel

private def box8291_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram0_left 0 0 0 4 (76557402444852) true).map Grid.toRows)
private def box8291_0_gram1_right : Option (Grid 12) := box8291_0_gram1_rightRows.map Grid.ofRows
private theorem box8291_0_gram1_right_eq : splitChild? row8291Orientation.signs box8291_0_gram0_left 0 0 0 4 (76557402444852) true = box8291_0_gram1_right := by decide +kernel

private def box8291_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram1_left.bind (run row8291Orientation.signs 8 0xa3612130632063419041804132404310))).map Grid.toRows)
private def box8291_0_gram2_run0 : Option (Grid 12) := box8291_0_gram2_run0Rows.map Grid.ofRows
private theorem box8291_0_gram2_run0_eq : (box8291_0_gram1_left.bind (run row8291Orientation.signs 8 0xa3612130632063419041804132404310)) = box8291_0_gram2_run0 := by decide +kernel

private theorem box8291_0_gram2_run : box8291_0_gram1_left.bind (run row8291Orientation.signs 8 0xa3612130632063419041804132404310) = box8291_0_gram2_run0 :=
  box8291_0_gram2_run0_eq

private def box8291_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram2_run0 0 0 0 6 (61246738316794) false).map Grid.toRows)
private def box8291_0_gram2_left : Option (Grid 12) := box8291_0_gram2_leftRows.map Grid.ofRows
private theorem box8291_0_gram2_left_eq : splitChild? row8291Orientation.signs box8291_0_gram2_run0 0 0 0 6 (61246738316794) false = box8291_0_gram2_left := by decide +kernel

private def box8291_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram2_run0 0 0 0 6 (61246738316794) true).map Grid.toRows)
private def box8291_0_gram2_right : Option (Grid 12) := box8291_0_gram2_rightRows.map Grid.ofRows
private theorem box8291_0_gram2_right_eq : splitChild? row8291Orientation.signs box8291_0_gram2_run0 0 0 0 6 (61246738316794) true = box8291_0_gram2_right := by decide +kernel

private def box8291_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram2_left.bind (run row8291Orientation.signs 5 0x40868064806260316320))).map Grid.toRows)
private def box8291_0_gram3_run0 : Option (Grid 12) := box8291_0_gram3_run0Rows.map Grid.ofRows
private theorem box8291_0_gram3_run0_eq : (box8291_0_gram2_left.bind (run row8291Orientation.signs 5 0x40868064806260316320)) = box8291_0_gram3_run0 := by decide +kernel

private theorem box8291_0_gram3_run : box8291_0_gram2_left.bind (run row8291Orientation.signs 5 0x40868064806260316320) = box8291_0_gram3_run0 :=
  box8291_0_gram3_run0_eq

def box8291_0_gram3 : Tree 12 := .close 5 0x40868064806260316320
private theorem box8291_0_gram3_checked : box8291_0_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_0_gram3_run (by decide +kernel)

private def box8291_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram2_right.bind (run row8291Orientation.signs 24 0x8031813083108342432182a02130321083a62196a286928682a0a32080a6a286a061a09890619084806480a680626320))).map Grid.toRows)
private def box8291_0_gram4_run0 : Option (Grid 12) := box8291_0_gram4_run0Rows.map Grid.ofRows
private theorem box8291_0_gram4_run0_eq : (box8291_0_gram2_right.bind (run row8291Orientation.signs 24 0x8031813083108342432182a02130321083a62196a286928682a0a32080a6a286a061a09890619084806480a680626320)) = box8291_0_gram4_run0 := by decide +kernel

private theorem box8291_0_gram4_run : box8291_0_gram2_right.bind (run row8291Orientation.signs 24 0x8031813083108342432182a02130321083a62196a286928682a0a32080a6a286a061a09890619084806480a680626320) = box8291_0_gram4_run0 :=
  box8291_0_gram4_run0_eq

def box8291_0_gram4 : Tree 12 := .close 24 0x8031813083108342432182a02130321083a62196a286928682a0a32080a6a286a061a09890619084806480a680626320
private theorem box8291_0_gram4_checked : box8291_0_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box8291_0_gram4_run (by decide +kernel)

def box8291_0_gram2 : Tree 12 := .split 8 0xa3612130632063419041804132404310 0 6 (61246738316794) box8291_0_gram3 box8291_0_gram4
private theorem box8291_0_gram2_checked : box8291_0_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_0_gram2_run box8291_0_gram2_left_eq box8291_0_gram2_right_eq box8291_0_gram3_checked box8291_0_gram4_checked

private def box8291_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram1_right.bind (run row8291Orientation.signs 32 0x42b3b483b342b43283403240b38783a6b2a542a5403187908340a3106310431090a860a880a6a286a086908690a460a48294704392616341a04180417041403121404310))).map Grid.toRows)
private def box8291_0_gram5_run0 : Option (Grid 12) := box8291_0_gram5_run0Rows.map Grid.ofRows
private theorem box8291_0_gram5_run0_eq : (box8291_0_gram1_right.bind (run row8291Orientation.signs 32 0x42b3b483b342b43283403240b38783a6b2a542a5403187908340a3106310431090a860a880a6a286a086908690a460a48294704392616341a04180417041403121404310)) = box8291_0_gram5_run0 := by decide +kernel

private def box8291_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram5_run0.bind (run row8291Orientation.signs 2 0x42b3b483))).map Grid.toRows)
private def box8291_0_gram5_run32 : Option (Grid 12) := box8291_0_gram5_run32Rows.map Grid.ofRows
private theorem box8291_0_gram5_run32_eq : (box8291_0_gram5_run0.bind (run row8291Orientation.signs 2 0x42b3b483)) = box8291_0_gram5_run32 := by decide +kernel

private theorem box8291_0_gram5_run : box8291_0_gram1_right.bind (run row8291Orientation.signs 34 0x42b3b483b342b43283403240b38783a6b2a542a5403187908340a3106310431090a860a880a6a286a086908690a460a48294704392616341a04180417041403121404310) = box8291_0_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 2 0x42b3b483b342b43283403240b38783a6b2a542a5403187908340a3106310431090a860a880a6a286a086908690a460a48294704392616341a04180417041403121404310 box8291_0_gram5_run0_eq (box8291_0_gram5_run32_eq)

def box8291_0_gram5 : Tree 12 := .close 34 0x42b3b483b342b43283403240b38783a6b2a542a5403187908340a3106310431090a860a880a6a286a086908690a460a48294704392616341a04180417041403121404310
private theorem box8291_0_gram5_checked : box8291_0_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_0_gram5_run (by decide +kernel)

def box8291_0_gram1 : Tree 12 := .split 0 0x0 0 4 (76557402444852) box8291_0_gram2 box8291_0_gram5
private theorem box8291_0_gram1_checked : box8291_0_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_0_gram1_run box8291_0_gram1_left_eq box8291_0_gram1_right_eq box8291_0_gram2_checked box8291_0_gram5_checked

private def box8291_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram0_right.bind (run row8291Orientation.signs 2 0x50624061))).map Grid.toRows)
private def box8291_0_gram6_run0 : Option (Grid 12) := box8291_0_gram6_run0Rows.map Grid.ofRows
private theorem box8291_0_gram6_run0_eq : (box8291_0_gram0_right.bind (run row8291Orientation.signs 2 0x50624061)) = box8291_0_gram6_run0 := by decide +kernel

private theorem box8291_0_gram6_run : box8291_0_gram0_right.bind (run row8291Orientation.signs 2 0x50624061) = box8291_0_gram6_run0 :=
  box8291_0_gram6_run0_eq

private def box8291_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram6_run0 0 0 0 4 (75879409987248) false).map Grid.toRows)
private def box8291_0_gram6_left : Option (Grid 12) := box8291_0_gram6_leftRows.map Grid.ofRows
private theorem box8291_0_gram6_left_eq : splitChild? row8291Orientation.signs box8291_0_gram6_run0 0 0 0 4 (75879409987248) false = box8291_0_gram6_left := by decide +kernel

private def box8291_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram6_run0 0 0 0 4 (75879409987248) true).map Grid.toRows)
private def box8291_0_gram6_right : Option (Grid 12) := box8291_0_gram6_rightRows.map Grid.ofRows
private theorem box8291_0_gram6_right_eq : splitChild? row8291Orientation.signs box8291_0_gram6_run0 0 0 0 4 (75879409987248) true = box8291_0_gram6_right := by decide +kernel

private def box8291_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram6_left.bind (run row8291Orientation.signs 3 0x703171434310))).map Grid.toRows)
private def box8291_0_gram7_run0 : Option (Grid 12) := box8291_0_gram7_run0Rows.map Grid.ofRows
private theorem box8291_0_gram7_run0_eq : (box8291_0_gram6_left.bind (run row8291Orientation.signs 3 0x703171434310)) = box8291_0_gram7_run0 := by decide +kernel

private theorem box8291_0_gram7_run : box8291_0_gram6_left.bind (run row8291Orientation.signs 3 0x703171434310) = box8291_0_gram7_run0 :=
  box8291_0_gram7_run0_eq

private def box8291_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram7_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box8291_0_gram7_left : Option (Grid 12) := box8291_0_gram7_leftRows.map Grid.ofRows
private theorem box8291_0_gram7_left_eq : splitChild? row8291Orientation.signs box8291_0_gram7_run0 0 0 0 6 (156520458802562) false = box8291_0_gram7_left := by decide +kernel

private def box8291_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram7_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box8291_0_gram7_right : Option (Grid 12) := box8291_0_gram7_rightRows.map Grid.ofRows
private theorem box8291_0_gram7_right_eq : splitChild? row8291Orientation.signs box8291_0_gram7_run0 0 0 0 6 (156520458802562) true = box8291_0_gram7_right := by decide +kernel

private theorem box8291_0_gram8_run : box8291_0_gram7_left.bind (run row8291Orientation.signs 0 0x0) = box8291_0_gram7_left :=
  run_from_zero row8291Orientation.signs 0 box8291_0_gram7_left

private def box8291_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram7_left 0 0 0 4 (44744644030579) false).map Grid.toRows)
private def box8291_0_gram8_left : Option (Grid 12) := box8291_0_gram8_leftRows.map Grid.ofRows
private theorem box8291_0_gram8_left_eq : splitChild? row8291Orientation.signs box8291_0_gram7_left 0 0 0 4 (44744644030579) false = box8291_0_gram8_left := by decide +kernel

private def box8291_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram7_left 0 0 0 4 (44744644030579) true).map Grid.toRows)
private def box8291_0_gram8_right : Option (Grid 12) := box8291_0_gram8_rightRows.map Grid.ofRows
private theorem box8291_0_gram8_right_eq : splitChild? row8291Orientation.signs box8291_0_gram7_left 0 0 0 4 (44744644030579) true = box8291_0_gram8_right := by decide +kernel

private def box8291_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram8_left.bind (run row8291Orientation.signs 32 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a792926143217240324021308296a2867043a04292614321324021402130829642a59261432132402140a28642a58296a2868294764292617240723021307043324021404310))).map Grid.toRows)
private def box8291_0_gram9_run0 : Option (Grid 12) := box8291_0_gram9_run0Rows.map Grid.ofRows
private theorem box8291_0_gram9_run0_eq : (box8291_0_gram8_left.bind (run row8291Orientation.signs 32 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a792926143217240324021308296a2867043a04292614321324021402130829642a59261432132402140a28642a58296a2868294764292617240723021307043324021404310)) = box8291_0_gram9_run0 := by decide +kernel

private def box8291_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram9_run0.bind (run row8291Orientation.signs 32 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a79292614321))).map Grid.toRows)
private def box8291_0_gram9_run32 : Option (Grid 12) := box8291_0_gram9_run32Rows.map Grid.ofRows
private theorem box8291_0_gram9_run32_eq : (box8291_0_gram9_run0.bind (run row8291Orientation.signs 32 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a79292614321)) = box8291_0_gram9_run32 := by decide +kernel

private def box8291_0_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram9_run32.bind (run row8291Orientation.signs 32 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792))).map Grid.toRows)
private def box8291_0_gram9_run64 : Option (Grid 12) := box8291_0_gram9_run64Rows.map Grid.ofRows
private theorem box8291_0_gram9_run64_eq : (box8291_0_gram9_run32.bind (run row8291Orientation.signs 32 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792)) = box8291_0_gram9_run64 := by decide +kernel

private def box8291_0_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram9_run64.bind (run row8291Orientation.signs 6 0x958485925492856295a865a8))).map Grid.toRows)
private def box8291_0_gram9_run96 : Option (Grid 12) := box8291_0_gram9_run96Rows.map Grid.ofRows
private theorem box8291_0_gram9_run96_eq : (box8291_0_gram9_run64.bind (run row8291Orientation.signs 6 0x958485925492856295a865a8)) = box8291_0_gram9_run96 := by decide +kernel

private theorem box8291_0_gram9_run : box8291_0_gram8_left.bind (run row8291Orientation.signs 102 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a792926143217240324021308296a2867043a04292614321324021402130829642a59261432132402140a28642a58296a2868294764292617240723021307043324021404310) = box8291_0_gram9_run96 :=
  run_from_eq row8291Orientation.signs 32 70 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a792926143217240324021308296a2867043a04292614321324021402130829642a59261432132402140a28642a58296a2868294764292617240723021307043324021404310 box8291_0_gram9_run0_eq (run_from_eq row8291Orientation.signs 32 38 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a79292614321 box8291_0_gram9_run32_eq (run_from_eq row8291Orientation.signs 32 6 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792 box8291_0_gram9_run64_eq (box8291_0_gram9_run96_eq)))

def box8291_0_gram9 : Tree 12 := .close 102 0x958485925492856295a865a885b795a6928682a582948562754087a965a885b78296704354a250a2a79292614321754072402140213087a9a098a286a07642a582945074704354a250a2a792806290429261432175407240324021402130a09880a68296a286a07642a582947043806290429261432132402140213076a98296a28642a590a4a792926143217240324021308296a2867043a04292614321324021402130829642a59261432132402140a28642a58296a2868294764292617240723021307043324021404310
private theorem box8291_0_gram9_checked : box8291_0_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box8291_0_gram9_run (by decide +kernel)

private def box8291_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram8_right.bind (run row8291Orientation.signs 19 0x742072b5b2a542a5b24375407240b397a2867043b34293425042829192617241324021404310))).map Grid.toRows)
private def box8291_0_gram10_run0 : Option (Grid 12) := box8291_0_gram10_run0Rows.map Grid.ofRows
private theorem box8291_0_gram10_run0_eq : (box8291_0_gram8_right.bind (run row8291Orientation.signs 19 0x742072b5b2a542a5b24375407240b397a2867043b34293425042829192617241324021404310)) = box8291_0_gram10_run0 := by decide +kernel

private theorem box8291_0_gram10_run : box8291_0_gram8_right.bind (run row8291Orientation.signs 19 0x742072b5b2a542a5b24375407240b397a2867043b34293425042829192617241324021404310) = box8291_0_gram10_run0 :=
  box8291_0_gram10_run0_eq

def box8291_0_gram10 : Tree 12 := .close 19 0x742072b5b2a542a5b24375407240b397a2867043b34293425042829192617241324021404310
private theorem box8291_0_gram10_checked : box8291_0_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_0_gram10_run (by decide +kernel)

def box8291_0_gram8 : Tree 12 := .split 0 0x0 0 4 (44744644030579) box8291_0_gram9 box8291_0_gram10
private theorem box8291_0_gram8_checked : box8291_0_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box8291_0_gram8_run box8291_0_gram8_left_eq box8291_0_gram8_right_eq box8291_0_gram9_checked box8291_0_gram10_checked

private def box8291_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram7_right.bind (run row8291Orientation.signs 4 0x908480a6a0645062))).map Grid.toRows)
private def box8291_0_gram11_run0 : Option (Grid 12) := box8291_0_gram11_run0Rows.map Grid.ofRows
private theorem box8291_0_gram11_run0_eq : (box8291_0_gram7_right.bind (run row8291Orientation.signs 4 0x908480a6a0645062)) = box8291_0_gram11_run0 := by decide +kernel

private theorem box8291_0_gram11_run : box8291_0_gram7_right.bind (run row8291Orientation.signs 4 0x908480a6a0645062) = box8291_0_gram11_run0 :=
  box8291_0_gram11_run0_eq

private def box8291_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram11_run0 0 0 0 4 (44744644030579) false).map Grid.toRows)
private def box8291_0_gram11_left : Option (Grid 12) := box8291_0_gram11_leftRows.map Grid.ofRows
private theorem box8291_0_gram11_left_eq : splitChild? row8291Orientation.signs box8291_0_gram11_run0 0 0 0 4 (44744644030579) false = box8291_0_gram11_left := by decide +kernel

private def box8291_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_0_gram11_run0 0 0 0 4 (44744644030579) true).map Grid.toRows)
private def box8291_0_gram11_right : Option (Grid 12) := box8291_0_gram11_rightRows.map Grid.ofRows
private theorem box8291_0_gram11_right_eq : splitChild? row8291Orientation.signs box8291_0_gram11_run0 0 0 0 4 (44744644030579) true = box8291_0_gram11_right := by decide +kernel

private def box8291_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram11_left.bind (run row8291Orientation.signs 32 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a792904292614321724032402130a0988296a286829480947043904292614321324021402130829642a59261432132402140a28642a58296a286829490629261723021307043324021404310))).map Grid.toRows)
private def box8291_0_gram12_run0 : Option (Grid 12) := box8291_0_gram12_run0Rows.map Grid.ofRows
private theorem box8291_0_gram12_run0_eq : (box8291_0_gram11_left.bind (run row8291Orientation.signs 32 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a792904292614321724032402130a0988296a286829480947043904292614321324021402130829642a59261432132402140a28642a58296a286829490629261723021307043324021404310)) = box8291_0_gram12_run0 := by decide +kernel

private def box8291_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram12_run0.bind (run row8291Orientation.signs 32 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a79290429261432172403240))).map Grid.toRows)
private def box8291_0_gram12_run32 : Option (Grid 12) := box8291_0_gram12_run32Rows.map Grid.ofRows
private theorem box8291_0_gram12_run32_eq : (box8291_0_gram12_run0.bind (run row8291Orientation.signs 32 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a79290429261432172403240)) = box8291_0_gram12_run32 := by decide +kernel

private def box8291_0_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram12_run32.bind (run row8291Orientation.signs 29 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140))).map Grid.toRows)
private def box8291_0_gram12_run64 : Option (Grid 12) := box8291_0_gram12_run64Rows.map Grid.ofRows
private theorem box8291_0_gram12_run64_eq : (box8291_0_gram12_run32.bind (run row8291Orientation.signs 29 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140)) = box8291_0_gram12_run64 := by decide +kernel

private theorem box8291_0_gram12_run : box8291_0_gram11_left.bind (run row8291Orientation.signs 93 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a792904292614321724032402130a0988296a286829480947043904292614321324021402130829642a59261432132402140a28642a58296a286829490629261723021307043324021404310) = box8291_0_gram12_run64 :=
  run_from_eq row8291Orientation.signs 32 61 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a792904292614321724032402130a0988296a286829480947043904292614321324021402130829642a59261432132402140a28642a58296a286829490629261723021307043324021404310 box8291_0_gram12_run0_eq (run_from_eq row8291Orientation.signs 32 29 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a79290429261432172403240 box8291_0_gram12_run32_eq (box8291_0_gram12_run64_eq))

def box8291_0_gram12 : Tree 12 := .close 93 0x9085809490849054859250626591859095806520512095a885b795a680a6928682a5a085829480945074704354a2506290429261432175402140213087a965a885b7a28642a55074704365a254a250a2a79243217540724032402140213087a9a0988296a28642a5704354a250a2a792904292614321724032402130a0988296a286829480947043904292614321324021402130829642a59261432132402140a28642a58296a286829490629261723021307043324021404310
private theorem box8291_0_gram12_checked : box8291_0_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_0_gram12_run (by decide +kernel)

private def box8291_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram11_right.bind (run row8291Orientation.signs 27 0x40755074704350a27452754254a0754072404310a098409880a6a28650a482948094a064704390625062604292617241654021404310))).map Grid.toRows)
private def box8291_0_gram13_run0 : Option (Grid 12) := box8291_0_gram13_run0Rows.map Grid.ofRows
private theorem box8291_0_gram13_run0_eq : (box8291_0_gram11_right.bind (run row8291Orientation.signs 27 0x40755074704350a27452754254a0754072404310a098409880a6a28650a482948094a064704390625062604292617241654021404310)) = box8291_0_gram13_run0 := by decide +kernel

private theorem box8291_0_gram13_run : box8291_0_gram11_right.bind (run row8291Orientation.signs 27 0x40755074704350a27452754254a0754072404310a098409880a6a28650a482948094a064704390625062604292617241654021404310) = box8291_0_gram13_run0 :=
  box8291_0_gram13_run0_eq

def box8291_0_gram13 : Tree 12 := .close 27 0x40755074704350a27452754254a0754072404310a098409880a6a28650a482948094a064704390625062604292617241654021404310
private theorem box8291_0_gram13_checked : box8291_0_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box8291_0_gram13_run (by decide +kernel)

def box8291_0_gram11 : Tree 12 := .split 4 0x908480a6a0645062 0 4 (44744644030579) box8291_0_gram12 box8291_0_gram13
private theorem box8291_0_gram11_checked : box8291_0_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box8291_0_gram11_run box8291_0_gram11_left_eq box8291_0_gram11_right_eq box8291_0_gram12_checked box8291_0_gram13_checked

def box8291_0_gram7 : Tree 12 := .split 3 0x703171434310 0 6 (156520458802562) box8291_0_gram8 box8291_0_gram11
private theorem box8291_0_gram7_checked : box8291_0_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box8291_0_gram7_run box8291_0_gram7_left_eq box8291_0_gram7_right_eq box8291_0_gram8_checked box8291_0_gram11_checked

private def box8291_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram6_right.bind (run row8291Orientation.signs 32 0x82b7b28772b5b2a58294b2437243b34287907290754032404310b487b387a286b2a542a55074704354a240318790829083404310a286829480949084704390629261804170416041403121404310))).map Grid.toRows)
private def box8291_0_gram14_run0 : Option (Grid 12) := box8291_0_gram14_run0Rows.map Grid.ofRows
private theorem box8291_0_gram14_run0_eq : (box8291_0_gram6_right.bind (run row8291Orientation.signs 32 0x82b7b28772b5b2a58294b2437243b34287907290754032404310b487b387a286b2a542a55074704354a240318790829083404310a286829480949084704390629261804170416041403121404310)) = box8291_0_gram14_run0 := by decide +kernel

private def box8291_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_0_gram14_run0.bind (run row8291Orientation.signs 7 0x82b7b28772b5b2a58294b2437243))).map Grid.toRows)
private def box8291_0_gram14_run32 : Option (Grid 12) := box8291_0_gram14_run32Rows.map Grid.ofRows
private theorem box8291_0_gram14_run32_eq : (box8291_0_gram14_run0.bind (run row8291Orientation.signs 7 0x82b7b28772b5b2a58294b2437243)) = box8291_0_gram14_run32 := by decide +kernel

private theorem box8291_0_gram14_run : box8291_0_gram6_right.bind (run row8291Orientation.signs 39 0x82b7b28772b5b2a58294b2437243b34287907290754032404310b487b387a286b2a542a55074704354a240318790829083404310a286829480949084704390629261804170416041403121404310) = box8291_0_gram14_run32 :=
  run_from_eq row8291Orientation.signs 32 7 0x82b7b28772b5b2a58294b2437243b34287907290754032404310b487b387a286b2a542a55074704354a240318790829083404310a286829480949084704390629261804170416041403121404310 box8291_0_gram14_run0_eq (box8291_0_gram14_run32_eq)

def box8291_0_gram14 : Tree 12 := .close 39 0x82b7b28772b5b2a58294b2437243b34287907290754032404310b487b387a286b2a542a55074704354a240318790829083404310a286829480949084704390629261804170416041403121404310
private theorem box8291_0_gram14_checked : box8291_0_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box8291_0_gram14_run (by decide +kernel)

def box8291_0_gram6 : Tree 12 := .split 2 0x50624061 0 4 (75879409987248) box8291_0_gram7 box8291_0_gram14
private theorem box8291_0_gram6_checked : box8291_0_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_0_gram6_run box8291_0_gram6_left_eq box8291_0_gram6_right_eq box8291_0_gram7_checked box8291_0_gram14_checked

def box8291_0_gram0 : Tree 12 := .split 14 0x321071434021214087a9b4a854a892a682a6729651a4a8648341a041 0 6 (108883598559678) box8291_0_gram1 box8291_0_gram6
private theorem box8291_0_gram0_checked : box8291_0_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_0_start = true :=
  Tree.checkToFrom_split_eq box8291_0_gram0_run box8291_0_gram0_left_eq box8291_0_gram0_right_eq box8291_0_gram1_checked box8291_0_gram6_checked

def box8291_0 : CoherenceTree 12 := .box box8291_0_gram0

theorem box8291_0_checked : box8291_0.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box8291_0_gram0)
    box8291_0_start_eq box8291_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
