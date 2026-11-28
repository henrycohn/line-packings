module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box05.Bounds

/-! # Gram checks for row 12133 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram138_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_5_gram170_run0 : Option (Grid 12) := box12133_5_gram170_run0Rows.map Grid.ofRows
private theorem box12133_5_gram170_run0_eq : (box12133_5_gram138_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_5_gram170_run0 := by decide +kernel

private theorem box12133_5_gram170_run : box12133_5_gram138_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_5_gram170_run0 :=
  box12133_5_gram170_run0_eq

private def box12133_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram170_run0 0 0 4 8 (62186883104299) false).map Grid.toRows)
private def box12133_5_gram170_left : Option (Grid 12) := box12133_5_gram170_leftRows.map Grid.ofRows
private theorem box12133_5_gram170_left_eq : splitChild? row12133Orientation.signs box12133_5_gram170_run0 0 0 4 8 (62186883104299) false = box12133_5_gram170_left := by decide +kernel

private def box12133_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram170_run0 0 0 4 8 (62186883104299) true).map Grid.toRows)
private def box12133_5_gram170_right : Option (Grid 12) := box12133_5_gram170_rightRows.map Grid.ofRows
private theorem box12133_5_gram170_right_eq : splitChild? row12133Orientation.signs box12133_5_gram170_run0 0 0 4 8 (62186883104299) true = box12133_5_gram170_right := by decide +kernel

private def box12133_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram170_left.bind (run row12133Orientation.signs 20 0x51a454b8b5805183b031b384438180315398b198814393814381b18481434381b498918481434381))).map Grid.toRows)
private def box12133_5_gram171_run0 : Option (Grid 12) := box12133_5_gram171_run0Rows.map Grid.ofRows
private theorem box12133_5_gram171_run0_eq : (box12133_5_gram170_left.bind (run row12133Orientation.signs 20 0x51a454b8b5805183b031b384438180315398b198814393814381b18481434381b498918481434381)) = box12133_5_gram171_run0 := by decide +kernel

private theorem box12133_5_gram171_run : box12133_5_gram170_left.bind (run row12133Orientation.signs 20 0x51a454b8b5805183b031b384438180315398b198814393814381b18481434381b498918481434381) = box12133_5_gram171_run0 :=
  box12133_5_gram171_run0_eq

private def box12133_5_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram171_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram171_left : Option (Grid 12) := box12133_5_gram171_leftRows.map Grid.ofRows
private theorem box12133_5_gram171_left_eq : splitChild? row12133Orientation.signs box12133_5_gram171_run0 0 0 1 10 (89116408366095) false = box12133_5_gram171_left := by decide +kernel

private def box12133_5_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram171_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram171_right : Option (Grid 12) := box12133_5_gram171_rightRows.map Grid.ofRows
private theorem box12133_5_gram171_right_eq : splitChild? row12133Orientation.signs box12133_5_gram171_run0 0 0 1 10 (89116408366095) true = box12133_5_gram171_right := by decide +kernel

private def box12133_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram171_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_5_gram172_run0 : Option (Grid 12) := box12133_5_gram172_run0Rows.map Grid.ofRows
private theorem box12133_5_gram172_run0_eq : (box12133_5_gram171_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_5_gram172_run0 := by decide +kernel

private theorem box12133_5_gram172_run : box12133_5_gram171_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_5_gram172_run0 :=
  box12133_5_gram172_run0_eq

private def box12133_5_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram172_run0 0 0 4 8 (44891883535399) false).map Grid.toRows)
private def box12133_5_gram172_left : Option (Grid 12) := box12133_5_gram172_leftRows.map Grid.ofRows
private theorem box12133_5_gram172_left_eq : splitChild? row12133Orientation.signs box12133_5_gram172_run0 0 0 4 8 (44891883535399) false = box12133_5_gram172_left := by decide +kernel

private def box12133_5_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram172_run0 0 0 4 8 (44891883535399) true).map Grid.toRows)
private def box12133_5_gram172_right : Option (Grid 12) := box12133_5_gram172_rightRows.map Grid.ofRows
private theorem box12133_5_gram172_right_eq : splitChild? row12133Orientation.signs box12133_5_gram172_run0 0 0 4 8 (44891883535399) true = box12133_5_gram172_right := by decide +kernel

private def box12133_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram172_left.bind (run row12133Orientation.signs 20 0xb052b5a1b2a15081a251ba41b0318031503151a951b8b498b398b198ba85938491848143ba81a841))).map Grid.toRows)
private def box12133_5_gram173_run0 : Option (Grid 12) := box12133_5_gram173_run0Rows.map Grid.ofRows
private theorem box12133_5_gram173_run0_eq : (box12133_5_gram172_left.bind (run row12133Orientation.signs 20 0xb052b5a1b2a15081a251ba41b0318031503151a951b8b498b398b198ba85938491848143ba81a841)) = box12133_5_gram173_run0 := by decide +kernel

private theorem box12133_5_gram173_run : box12133_5_gram172_left.bind (run row12133Orientation.signs 20 0xb052b5a1b2a15081a251ba41b0318031503151a951b8b498b398b198ba85938491848143ba81a841) = box12133_5_gram173_run0 :=
  box12133_5_gram173_run0_eq

def box12133_5_gram173 : Tree 12 := .close 20 0xb052b5a1b2a15081a251ba41b0318031503151a951b8b498b398b198ba85938491848143ba81a841
private theorem box12133_5_gram173_checked : box12133_5_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram172_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram173_run (by decide +kernel)

private def box12133_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram172_right.bind (run row12133Orientation.signs 26 0xb052b5a1b2a15081a251ba4151a95098b1a5ba8551a4b184b0849084b5a14081ba419031403154b8b498ba859384ba814381a841))).map Grid.toRows)
private def box12133_5_gram174_run0 : Option (Grid 12) := box12133_5_gram174_run0Rows.map Grid.ofRows
private theorem box12133_5_gram174_run0_eq : (box12133_5_gram172_right.bind (run row12133Orientation.signs 26 0xb052b5a1b2a15081a251ba4151a95098b1a5ba8551a4b184b0849084b5a14081ba419031403154b8b498ba859384ba814381a841)) = box12133_5_gram174_run0 := by decide +kernel

private theorem box12133_5_gram174_run : box12133_5_gram172_right.bind (run row12133Orientation.signs 26 0xb052b5a1b2a15081a251ba4151a95098b1a5ba8551a4b184b0849084b5a14081ba419031403154b8b498ba859384ba814381a841) = box12133_5_gram174_run0 :=
  box12133_5_gram174_run0_eq

def box12133_5_gram174 : Tree 12 := .close 26 0xb052b5a1b2a15081a251ba4151a95098b1a5ba8551a4b184b0849084b5a14081ba419031403154b8b498ba859384ba814381a841
private theorem box12133_5_gram174_checked : box12133_5_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram172_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram174_run (by decide +kernel)

def box12133_5_gram172 : Tree 12 := .split 1 0xa941 4 8 (44891883535399) box12133_5_gram173 box12133_5_gram174
private theorem box12133_5_gram172_checked : box12133_5_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram171_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram172_run box12133_5_gram172_left_eq box12133_5_gram172_right_eq box12133_5_gram173_checked box12133_5_gram174_checked

private def box12133_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram171_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941))).map Grid.toRows)
private def box12133_5_gram175_run0 : Option (Grid 12) := box12133_5_gram175_run0Rows.map Grid.ofRows
private theorem box12133_5_gram175_run0_eq : (box12133_5_gram171_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941)) = box12133_5_gram175_run0 := by decide +kernel

private theorem box12133_5_gram175_run : box12133_5_gram171_right.bind (run row12133Orientation.signs 4 0x805151a951a4a941) = box12133_5_gram175_run0 :=
  box12133_5_gram175_run0_eq

def box12133_5_gram175 : Tree 12 := .close 4 0x805151a951a4a941
private theorem box12133_5_gram175_checked : box12133_5_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram171_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram175_run (by decide +kernel)

def box12133_5_gram171 : Tree 12 := .split 20 0x51a454b8b5805183b031b384438180315398b198814393814381b18481434381b498918481434381 1 10 (89116408366095) box12133_5_gram172 box12133_5_gram175
private theorem box12133_5_gram171_checked : box12133_5_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram170_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram171_run box12133_5_gram171_left_eq box12133_5_gram171_right_eq box12133_5_gram172_checked box12133_5_gram175_checked

private def box12133_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram170_right.bind (run row12133Orientation.signs 7 0x403143b1b384b498b19891844381))).map Grid.toRows)
private def box12133_5_gram176_run0 : Option (Grid 12) := box12133_5_gram176_run0Rows.map Grid.ofRows
private theorem box12133_5_gram176_run0_eq : (box12133_5_gram170_right.bind (run row12133Orientation.signs 7 0x403143b1b384b498b19891844381)) = box12133_5_gram176_run0 := by decide +kernel

private theorem box12133_5_gram176_run : box12133_5_gram170_right.bind (run row12133Orientation.signs 7 0x403143b1b384b498b19891844381) = box12133_5_gram176_run0 :=
  box12133_5_gram176_run0_eq

private def box12133_5_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram176_run0 0 0 1 10 (89116408366095) false).map Grid.toRows)
private def box12133_5_gram176_left : Option (Grid 12) := box12133_5_gram176_leftRows.map Grid.ofRows
private theorem box12133_5_gram176_left_eq : splitChild? row12133Orientation.signs box12133_5_gram176_run0 0 0 1 10 (89116408366095) false = box12133_5_gram176_left := by decide +kernel

private def box12133_5_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram176_run0 0 0 1 10 (89116408366095) true).map Grid.toRows)
private def box12133_5_gram176_right : Option (Grid 12) := box12133_5_gram176_rightRows.map Grid.ofRows
private theorem box12133_5_gram176_right_eq : splitChild? row12133Orientation.signs box12133_5_gram176_run0 0 0 1 10 (89116408366095) true = box12133_5_gram176_right := by decide +kernel

private theorem box12133_5_gram177_run : box12133_5_gram176_left.bind (run row12133Orientation.signs 0 0x0) = box12133_5_gram176_left :=
  run_from_zero row12133Orientation.signs 0 box12133_5_gram176_left

private def box12133_5_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram176_left 0 0 1 8 (183192446181761) false).map Grid.toRows)
private def box12133_5_gram177_left : Option (Grid 12) := box12133_5_gram177_leftRows.map Grid.ofRows
private theorem box12133_5_gram177_left_eq : splitChild? row12133Orientation.signs box12133_5_gram176_left 0 0 1 8 (183192446181761) false = box12133_5_gram177_left := by decide +kernel

private def box12133_5_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram176_left 0 0 1 8 (183192446181761) true).map Grid.toRows)
private def box12133_5_gram177_right : Option (Grid 12) := box12133_5_gram177_rightRows.map Grid.ofRows
private theorem box12133_5_gram177_right_eq : splitChild? row12133Orientation.signs box12133_5_gram176_left 0 0 1 8 (183192446181761) true = box12133_5_gram177_right := by decide +kernel

private def box12133_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram177_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031))).map Grid.toRows)
private def box12133_5_gram178_run0 : Option (Grid 12) := box12133_5_gram178_run0Rows.map Grid.ofRows
private theorem box12133_5_gram178_run0_eq : (box12133_5_gram177_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031)) = box12133_5_gram178_run0 := by decide +kernel

private theorem box12133_5_gram178_run : box12133_5_gram177_left.bind (run row12133Orientation.signs 10 0xb580b084518340315398ba8493844381a8418031) = box12133_5_gram178_run0 :=
  box12133_5_gram178_run0_eq

private def box12133_5_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram178_run0 0 0 4 8 (79481882673199) false).map Grid.toRows)
private def box12133_5_gram178_left : Option (Grid 12) := box12133_5_gram178_leftRows.map Grid.ofRows
private theorem box12133_5_gram178_left_eq : splitChild? row12133Orientation.signs box12133_5_gram178_run0 0 0 4 8 (79481882673199) false = box12133_5_gram178_left := by decide +kernel

private def box12133_5_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram178_run0 0 0 4 8 (79481882673199) true).map Grid.toRows)
private def box12133_5_gram178_right : Option (Grid 12) := box12133_5_gram178_rightRows.map Grid.ofRows
private theorem box12133_5_gram178_right_eq : splitChild? row12133Orientation.signs box12133_5_gram178_run0 0 0 4 8 (79481882673199) true = box12133_5_gram178_right := by decide +kernel

private def box12133_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram178_left.bind (run row12133Orientation.signs 23 0x51ba51a991b8b1a5ba85a8b4b1a451a45183b5a1ba41a941b58054b8b4985398b198ba8593849184b0844381a841))).map Grid.toRows)
private def box12133_5_gram179_run0 : Option (Grid 12) := box12133_5_gram179_run0Rows.map Grid.ofRows
private theorem box12133_5_gram179_run0_eq : (box12133_5_gram178_left.bind (run row12133Orientation.signs 23 0x51ba51a991b8b1a5ba85a8b4b1a451a45183b5a1ba41a941b58054b8b4985398b198ba8593849184b0844381a841)) = box12133_5_gram179_run0 := by decide +kernel

private theorem box12133_5_gram179_run : box12133_5_gram178_left.bind (run row12133Orientation.signs 23 0x51ba51a991b8b1a5ba85a8b4b1a451a45183b5a1ba41a941b58054b8b4985398b198ba8593849184b0844381a841) = box12133_5_gram179_run0 :=
  box12133_5_gram179_run0_eq

def box12133_5_gram179 : Tree 12 := .close 23 0x51ba51a991b8b1a5ba85a8b4b1a451a45183b5a1ba41a941b58054b8b4985398b198ba8593849184b0844381a841
private theorem box12133_5_gram179_checked : box12133_5_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram178_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram179_run (by decide +kernel)

private def box12133_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram178_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841))).map Grid.toRows)
private def box12133_5_gram180_run0 : Option (Grid 12) := box12133_5_gram180_run0Rows.map Grid.ofRows
private theorem box12133_5_gram180_run0_eq : (box12133_5_gram178_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841)) = box12133_5_gram180_run0 := by decide +kernel

private theorem box12133_5_gram180_run : box12133_5_gram178_right.bind (run row12133Orientation.signs 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841) = box12133_5_gram180_run0 :=
  box12133_5_gram180_run0_eq

def box12133_5_gram180 : Tree 12 := .close 11 0xba41ba85a8b4b1a4b5a1ba41b498b198ba859184a841
private theorem box12133_5_gram180_checked : box12133_5_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram178_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram180_run (by decide +kernel)

def box12133_5_gram178 : Tree 12 := .split 10 0xb580b084518340315398ba8493844381a8418031 4 8 (79481882673199) box12133_5_gram179 box12133_5_gram180
private theorem box12133_5_gram178_checked : box12133_5_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram177_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram178_run box12133_5_gram178_left_eq box12133_5_gram178_right_eq box12133_5_gram179_checked box12133_5_gram180_checked

private def box12133_5_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram177_right.bind (run row12133Orientation.signs 28 0x108551a454b8b5a1b580ba8551a4b043ba414031b58054b8ba94b384b04343b1a9414031b580b1985198b3849184b08440834381a8418031))).map Grid.toRows)
private def box12133_5_gram181_run0 : Option (Grid 12) := box12133_5_gram181_run0Rows.map Grid.ofRows
private theorem box12133_5_gram181_run0_eq : (box12133_5_gram177_right.bind (run row12133Orientation.signs 28 0x108551a454b8b5a1b580ba8551a4b043ba414031b58054b8ba94b384b04343b1a9414031b580b1985198b3849184b08440834381a8418031)) = box12133_5_gram181_run0 := by decide +kernel

private theorem box12133_5_gram181_run : box12133_5_gram177_right.bind (run row12133Orientation.signs 28 0x108551a454b8b5a1b580ba8551a4b043ba414031b58054b8ba94b384b04343b1a9414031b580b1985198b3849184b08440834381a8418031) = box12133_5_gram181_run0 :=
  box12133_5_gram181_run0_eq

def box12133_5_gram181 : Tree 12 := .close 28 0x108551a454b8b5a1b580ba8551a4b043ba414031b58054b8ba94b384b04343b1a9414031b580b1985198b3849184b08440834381a8418031
private theorem box12133_5_gram181_checked : box12133_5_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram177_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram181_run (by decide +kernel)

def box12133_5_gram177 : Tree 12 := .split 0 0x0 1 8 (183192446181761) box12133_5_gram178 box12133_5_gram181
private theorem box12133_5_gram177_checked : box12133_5_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram176_left = true :=
  Tree.checkToFrom_split_eq box12133_5_gram177_run box12133_5_gram177_left_eq box12133_5_gram177_right_eq box12133_5_gram178_checked box12133_5_gram181_checked

private def box12133_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram176_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941))).map Grid.toRows)
private def box12133_5_gram182_run0 : Option (Grid 12) := box12133_5_gram182_run0Rows.map Grid.ofRows
private theorem box12133_5_gram182_run0_eq : (box12133_5_gram176_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941)) = box12133_5_gram182_run0 := by decide +kernel

private theorem box12133_5_gram182_run : box12133_5_gram176_right.bind (run row12133Orientation.signs 3 0x51a4ba94a941) = box12133_5_gram182_run0 :=
  box12133_5_gram182_run0_eq

private def box12133_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram182_run0 0 0 1 8 (183192446181761) false).map Grid.toRows)
private def box12133_5_gram182_left : Option (Grid 12) := box12133_5_gram182_leftRows.map Grid.ofRows
private theorem box12133_5_gram182_left_eq : splitChild? row12133Orientation.signs box12133_5_gram182_run0 0 0 1 8 (183192446181761) false = box12133_5_gram182_left := by decide +kernel

private def box12133_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_5_gram182_run0 0 0 1 8 (183192446181761) true).map Grid.toRows)
private def box12133_5_gram182_right : Option (Grid 12) := box12133_5_gram182_rightRows.map Grid.ofRows
private theorem box12133_5_gram182_right_eq : splitChild? row12133Orientation.signs box12133_5_gram182_run0 0 0 1 8 (183192446181761) true = box12133_5_gram182_right := by decide +kernel

private def box12133_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram182_left.bind (run row12133Orientation.signs 25 0x51a451ba54b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b0844381a8418031))).map Grid.toRows)
private def box12133_5_gram183_run0 : Option (Grid 12) := box12133_5_gram183_run0Rows.map Grid.ofRows
private theorem box12133_5_gram183_run0_eq : (box12133_5_gram182_left.bind (run row12133Orientation.signs 25 0x51a451ba54b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b0844381a8418031)) = box12133_5_gram183_run0 := by decide +kernel

private theorem box12133_5_gram183_run : box12133_5_gram182_left.bind (run row12133Orientation.signs 25 0x51a451ba54b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b0844381a8418031) = box12133_5_gram183_run0 :=
  box12133_5_gram183_run0_eq

def box12133_5_gram183 : Tree 12 := .close 25 0x51a451ba54b8ba85b5a1ba41b580b1a4b031ba85b1a4b580ba85b08451834031b5805398b198b3849384b0844381a8418031
private theorem box12133_5_gram183_checked : box12133_5_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram182_left = true :=
  Tree.checkToFrom_close_eq box12133_5_gram183_run (by decide +kernel)

private def box12133_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_5_gram182_right.bind (run row12133Orientation.signs 16 0x51a4519454b154a151b8b1a451a454b8ba85b580b1989184b0844083a8418031))).map Grid.toRows)
private def box12133_5_gram184_run0 : Option (Grid 12) := box12133_5_gram184_run0Rows.map Grid.ofRows
private theorem box12133_5_gram184_run0_eq : (box12133_5_gram182_right.bind (run row12133Orientation.signs 16 0x51a4519454b154a151b8b1a451a454b8ba85b580b1989184b0844083a8418031)) = box12133_5_gram184_run0 := by decide +kernel

private theorem box12133_5_gram184_run : box12133_5_gram182_right.bind (run row12133Orientation.signs 16 0x51a4519454b154a151b8b1a451a454b8ba85b580b1989184b0844083a8418031) = box12133_5_gram184_run0 :=
  box12133_5_gram184_run0_eq

def box12133_5_gram184 : Tree 12 := .close 16 0x51a4519454b154a151b8b1a451a454b8ba85b580b1989184b0844083a8418031
private theorem box12133_5_gram184_checked : box12133_5_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram182_right = true :=
  Tree.checkToFrom_close_eq box12133_5_gram184_run (by decide +kernel)

def box12133_5_gram182 : Tree 12 := .split 3 0x51a4ba94a941 1 8 (183192446181761) box12133_5_gram183 box12133_5_gram184
private theorem box12133_5_gram182_checked : box12133_5_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram176_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram182_run box12133_5_gram182_left_eq box12133_5_gram182_right_eq box12133_5_gram183_checked box12133_5_gram184_checked

def box12133_5_gram176 : Tree 12 := .split 7 0x403143b1b384b498b19891844381 1 10 (89116408366095) box12133_5_gram177 box12133_5_gram182
private theorem box12133_5_gram176_checked : box12133_5_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram176_run box12133_5_gram176_left_eq box12133_5_gram176_right_eq box12133_5_gram177_checked box12133_5_gram182_checked

def box12133_5_gram170 : Tree 12 := .split 1 0x8431 4 8 (62186883104299) box12133_5_gram171 box12133_5_gram176
theorem box12133_5_gram170_checked : box12133_5_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_5_gram138_right = true :=
  Tree.checkToFrom_split_eq box12133_5_gram170_run box12133_5_gram170_left_eq box12133_5_gram170_right_eq box12133_5_gram171_checked box12133_5_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
