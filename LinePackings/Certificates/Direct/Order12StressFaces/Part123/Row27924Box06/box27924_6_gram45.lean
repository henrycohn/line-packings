module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box06.Bounds

/-! # Gram checks for row 27924 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram17_right.bind (run row27924Orientation.signs 7 0x4375715454717154547171545471))).map Grid.toRows)
private def box27924_6_gram45_run0 : Option (Grid 12) := box27924_6_gram45_run0Rows.map Grid.ofRows
private theorem box27924_6_gram45_run0_eq : (box27924_6_gram17_right.bind (run row27924Orientation.signs 7 0x4375715454717154547171545471)) = box27924_6_gram45_run0 := by decide +kernel

private theorem box27924_6_gram45_run : box27924_6_gram17_right.bind (run row27924Orientation.signs 7 0x4375715454717154547171545471) = box27924_6_gram45_run0 :=
  box27924_6_gram45_run0_eq

private def box27924_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram45_run0 0 0 3 7 (58814140639893) false).map Grid.toRows)
private def box27924_6_gram45_left : Option (Grid 12) := box27924_6_gram45_leftRows.map Grid.ofRows
private theorem box27924_6_gram45_left_eq : splitChild? row27924Orientation.signs box27924_6_gram45_run0 0 0 3 7 (58814140639893) false = box27924_6_gram45_left := by decide +kernel

private def box27924_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram45_run0 0 0 3 7 (58814140639893) true).map Grid.toRows)
private def box27924_6_gram45_right : Option (Grid 12) := box27924_6_gram45_rightRows.map Grid.ofRows
private theorem box27924_6_gram45_right_eq : splitChild? row27924Orientation.signs box27924_6_gram45_run0 0 0 3 7 (58814140639893) true = box27924_6_gram45_right := by decide +kernel

private def box27924_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram45_left.bind (run row27924Orientation.signs 32 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a352978154715341504140313270a2b6a5747154b27352739173ba53b753a253a0539143a3525471437150715341703132704375a57471549783a7815471537143717031))).map Grid.toRows)
private def box27924_6_gram46_run0 : Option (Grid 12) := box27924_6_gram46_run0Rows.map Grid.ofRows
private theorem box27924_6_gram46_run0_eq : (box27924_6_gram45_left.bind (run row27924Orientation.signs 32 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a352978154715341504140313270a2b6a5747154b27352739173ba53b753a253a0539143a3525471437150715341703132704375a57471549783a7815471537143717031)) = box27924_6_gram46_run0 := by decide +kernel

private def box27924_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram46_run0.bind (run row27924Orientation.signs 15 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a3529781))).map Grid.toRows)
private def box27924_6_gram46_run32 : Option (Grid 12) := box27924_6_gram46_run32Rows.map Grid.ofRows
private theorem box27924_6_gram46_run32_eq : (box27924_6_gram46_run0.bind (run row27924Orientation.signs 15 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a3529781)) = box27924_6_gram46_run32 := by decide +kernel

private theorem box27924_6_gram46_run : box27924_6_gram45_left.bind (run row27924Orientation.signs 47 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a352978154715341504140313270a2b6a5747154b27352739173ba53b753a253a0539143a3525471437150715341703132704375a57471549783a7815471537143717031) = box27924_6_gram46_run32 :=
  run_from_eq row27924Orientation.signs 32 15 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a352978154715341504140313270a2b6a5747154b27352739173ba53b753a253a0539143a3525471437150715341703132704375a57471549783a7815471537143717031 box27924_6_gram46_run0_eq (box27924_6_gram46_run32_eq)

def box27924_6_gram46 : Tree 12 := .close 47 0x90a4a052a0919471a2b6a5747154b27352739173ba53b753a253a352978154715341504140313270a2b6a5747154b27352739173ba53b753a253a0539143a3525471437150715341703132704375a57471549783a7815471537143717031
private theorem box27924_6_gram46_checked : box27924_6_gram46.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram46_run (by decide +kernel)

private def box27924_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram45_right.bind (run row27924Orientation.signs 32 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475a184a574715481732173ba53b253a352a2818471547143715341327071545471437182717031715492838273547132702150b897a57471549783a78154717031))).map Grid.toRows)
private def box27924_6_gram47_run0 : Option (Grid 12) := box27924_6_gram47_run0Rows.map Grid.ofRows
private theorem box27924_6_gram47_run0_eq : (box27924_6_gram45_right.bind (run row27924Orientation.signs 32 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475a184a574715481732173ba53b253a352a2818471547143715341327071545471437182717031715492838273547132702150b897a57471549783a78154717031)) = box27924_6_gram47_run0 := by decide +kernel

private def box27924_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram47_run0.bind (run row27924Orientation.signs 32 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475))).map Grid.toRows)
private def box27924_6_gram47_run32 : Option (Grid 12) := box27924_6_gram47_run32Rows.map Grid.ofRows
private theorem box27924_6_gram47_run32_eq : (box27924_6_gram47_run0.bind (run row27924Orientation.signs 32 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475)) = box27924_6_gram47_run32 := by decide +kernel

private def box27924_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram47_run32.bind (run row27924Orientation.signs 7 0xa2b6ba53a352a281a2b6a574a174))).map Grid.toRows)
private def box27924_6_gram47_run64 : Option (Grid 12) := box27924_6_gram47_run64Rows.map Grid.ofRows
private theorem box27924_6_gram47_run64_eq : (box27924_6_gram47_run32.bind (run row27924Orientation.signs 7 0xa2b6ba53a352a281a2b6a574a174)) = box27924_6_gram47_run64 := by decide +kernel

private theorem box27924_6_gram47_run : box27924_6_gram45_right.bind (run row27924Orientation.signs 71 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475a184a574715481732173ba53b253a352a2818471547143715341327071545471437182717031715492838273547132702150b897a57471549783a78154717031) = box27924_6_gram47_run64 :=
  run_from_eq row27924Orientation.signs 32 39 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475a184a574715481732173ba53b253a352a2818471547143715341327071545471437182717031715492838273547132702150b897a57471549783a78154717031 box27924_6_gram47_run0_eq (run_from_eq row27924Orientation.signs 32 7 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475 box27924_6_gram47_run32_eq (box27924_6_gram47_run64_eq))

private def box27924_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram47_run64 0 0 3 7 (78189156916851) false).map Grid.toRows)
private def box27924_6_gram47_left : Option (Grid 12) := box27924_6_gram47_leftRows.map Grid.ofRows
private theorem box27924_6_gram47_left_eq : splitChild? row27924Orientation.signs box27924_6_gram47_run64 0 0 3 7 (78189156916851) false = box27924_6_gram47_left := by decide +kernel

private def box27924_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_6_gram47_run64 0 0 3 7 (78189156916851) true).map Grid.toRows)
private def box27924_6_gram47_right : Option (Grid 12) := box27924_6_gram47_rightRows.map Grid.ofRows
private theorem box27924_6_gram47_right_eq : splitChild? row27924Orientation.signs box27924_6_gram47_run64 0 0 3 7 (78189156916851) true = box27924_6_gram47_right := by decide +kernel

private def box27924_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram47_left.bind (run row27924Orientation.signs 26 0x321021a93297a2b692b6b2a696a5ba84a574a274a174a7939783b8739573b273927391732173b753b4534253a352537143713270))).map Grid.toRows)
private def box27924_6_gram48_run0 : Option (Grid 12) := box27924_6_gram48_run0Rows.map Grid.ofRows
private theorem box27924_6_gram48_run0_eq : (box27924_6_gram47_left.bind (run row27924Orientation.signs 26 0x321021a93297a2b692b6b2a696a5ba84a574a274a174a7939783b8739573b273927391732173b753b4534253a352537143713270)) = box27924_6_gram48_run0 := by decide +kernel

private theorem box27924_6_gram48_run : box27924_6_gram47_left.bind (run row27924Orientation.signs 26 0x321021a93297a2b692b6b2a696a5ba84a574a274a174a7939783b8739573b273927391732173b753b4534253a352537143713270) = box27924_6_gram48_run0 :=
  box27924_6_gram48_run0_eq

def box27924_6_gram48 : Tree 12 := .close 26 0x321021a93297a2b692b6b2a696a5ba84a574a274a174a7939783b8739573b273927391732173b753b4534253a352537143713270
private theorem box27924_6_gram48_checked : box27924_6_gram48.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27924_6_gram48_run (by decide +kernel)

private def box27924_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_6_gram47_right.bind (run row27924Orientation.signs 15 0x521021a8a2b6ba84a184b87382738173b753b453b2535043537143713271))).map Grid.toRows)
private def box27924_6_gram49_run0 : Option (Grid 12) := box27924_6_gram49_run0Rows.map Grid.ofRows
private theorem box27924_6_gram49_run0_eq : (box27924_6_gram47_right.bind (run row27924Orientation.signs 15 0x521021a8a2b6ba84a184b87382738173b753b453b2535043537143713271)) = box27924_6_gram49_run0 := by decide +kernel

private theorem box27924_6_gram49_run : box27924_6_gram47_right.bind (run row27924Orientation.signs 15 0x521021a8a2b6ba84a184b87382738173b753b453b2535043537143713271) = box27924_6_gram49_run0 :=
  box27924_6_gram49_run0_eq

def box27924_6_gram49 : Tree 12 := .close 15 0x521021a8a2b6ba84a184b87382738173b753b453b2535043537143713271
private theorem box27924_6_gram49_checked : box27924_6_gram49.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27924_6_gram49_run (by decide +kernel)

def box27924_6_gram47 : Tree 12 := .split 71 0xa2b6ba53a352a281a2b6a574a174ba53a352a781a281a2b6a574a17482732173ba53b253a352a78153413270a2b6a1848173ba53b253a5747154a352a781a28184715471437153417031a2b6b475a184a574715481732173ba53b253a352a2818471547143715341327071545471437182717031715492838273547132702150b897a57471549783a78154717031 3 7 (78189156916851) box27924_6_gram48 box27924_6_gram49
private theorem box27924_6_gram47_checked : box27924_6_gram47.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram47_run box27924_6_gram47_left_eq box27924_6_gram47_right_eq box27924_6_gram48_checked box27924_6_gram49_checked

def box27924_6_gram45 : Tree 12 := .split 7 0x4375715454717154547171545471 3 7 (58814140639893) box27924_6_gram46 box27924_6_gram47
theorem box27924_6_gram45_checked : box27924_6_gram45.checkToFrom row27924Orientation.signs (fun _ => false) box27924_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box27924_6_gram45_run box27924_6_gram45_left_eq box27924_6_gram45_right_eq box27924_6_gram46_checked box27924_6_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
