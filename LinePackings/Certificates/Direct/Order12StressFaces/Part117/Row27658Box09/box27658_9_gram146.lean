module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram145_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_9_gram146_run0 : Option (Grid 12) := box27658_9_gram146_run0Rows.map Grid.ofRows
private theorem box27658_9_gram146_run0_eq : (box27658_9_gram145_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_9_gram146_run0 := by decide +kernel

private theorem box27658_9_gram146_run : box27658_9_gram145_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_9_gram146_run0 :=
  box27658_9_gram146_run0_eq

private def box27658_9_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram146_run0 0 0 0 7 (124633301410354) false).map Grid.toRows)
private def box27658_9_gram146_left : Option (Grid 12) := box27658_9_gram146_leftRows.map Grid.ofRows
private theorem box27658_9_gram146_left_eq : splitChild? row27658Orientation.signs box27658_9_gram146_run0 0 0 0 7 (124633301410354) false = box27658_9_gram146_left := by decide +kernel

private def box27658_9_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram146_run0 0 0 0 7 (124633301410354) true).map Grid.toRows)
private def box27658_9_gram146_right : Option (Grid 12) := box27658_9_gram146_rightRows.map Grid.ofRows
private theorem box27658_9_gram146_right_eq : splitChild? row27658Orientation.signs box27658_9_gram146_run0 0 0 0 7 (124633301410354) true = box27658_9_gram146_right := by decide +kernel

private def box27658_9_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram146_left.bind (run row27658Orientation.signs 4 0x9540403143717310))).map Grid.toRows)
private def box27658_9_gram147_run0 : Option (Grid 12) := box27658_9_gram147_run0Rows.map Grid.ofRows
private theorem box27658_9_gram147_run0_eq : (box27658_9_gram146_left.bind (run row27658Orientation.signs 4 0x9540403143717310)) = box27658_9_gram147_run0 := by decide +kernel

private theorem box27658_9_gram147_run : box27658_9_gram146_left.bind (run row27658Orientation.signs 4 0x9540403143717310) = box27658_9_gram147_run0 :=
  box27658_9_gram147_run0_eq

private def box27658_9_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram147_run0 0 0 1 7 (-86261435337567) false).map Grid.toRows)
private def box27658_9_gram147_left : Option (Grid 12) := box27658_9_gram147_leftRows.map Grid.ofRows
private theorem box27658_9_gram147_left_eq : splitChild? row27658Orientation.signs box27658_9_gram147_run0 0 0 1 7 (-86261435337567) false = box27658_9_gram147_left := by decide +kernel

private def box27658_9_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram147_run0 0 0 1 7 (-86261435337567) true).map Grid.toRows)
private def box27658_9_gram147_right : Option (Grid 12) := box27658_9_gram147_rightRows.map Grid.ofRows
private theorem box27658_9_gram147_right_eq : splitChild? row27658Orientation.signs box27658_9_gram147_run0 0 0 1 7 (-86261435337567) true = box27658_9_gram147_right := by decide +kernel

private def box27658_9_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram147_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a265b593b1939150b7409540914065bab695b593b283b08365735273905353415041403182709540b384617390537632547153714371827180715071327021707310))).map Grid.toRows)
private def box27658_9_gram148_run0 : Option (Grid 12) := box27658_9_gram148_run0Rows.map Grid.ofRows
private theorem box27658_9_gram148_run0_eq : (box27658_9_gram147_left.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a265b593b1939150b7409540914065bab695b593b283b08365735273905353415041403182709540b384617390537632547153714371827180715071327021707310)) = box27658_9_gram148_run0 := by decide +kernel

private def box27658_9_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram148_run0.bind (run row27658Orientation.signs 6 0x21b8b176b6a5b2a56175a265))).map Grid.toRows)
private def box27658_9_gram148_run32 : Option (Grid 12) := box27658_9_gram148_run32Rows.map Grid.ofRows
private theorem box27658_9_gram148_run32_eq : (box27658_9_gram148_run0.bind (run row27658Orientation.signs 6 0x21b8b176b6a5b2a56175a265)) = box27658_9_gram148_run32 := by decide +kernel

private theorem box27658_9_gram148_run : box27658_9_gram147_left.bind (run row27658Orientation.signs 38 0x21b8b176b6a5b2a56175a265b593b1939150b7409540914065bab695b593b283b08365735273905353415041403182709540b384617390537632547153714371827180715071327021707310) = box27658_9_gram148_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x21b8b176b6a5b2a56175a265b593b1939150b7409540914065bab695b593b283b08365735273905353415041403182709540b384617390537632547153714371827180715071327021707310 box27658_9_gram148_run0_eq (box27658_9_gram148_run32_eq)

def box27658_9_gram148 : Tree 12 := .close 38 0x21b8b176b6a5b2a56175a265b593b1939150b7409540914065bab695b593b283b08365735273905353415041403182709540b384617390537632547153714371827180715071327021707310
private theorem box27658_9_gram148_checked : box27658_9_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram147_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram148_run (by decide +kernel)

private def box27658_9_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram147_right.bind (run row27658Orientation.signs 9 0xb5939540905353414031b384547143715071))).map Grid.toRows)
private def box27658_9_gram149_run0 : Option (Grid 12) := box27658_9_gram149_run0Rows.map Grid.ofRows
private theorem box27658_9_gram149_run0_eq : (box27658_9_gram147_right.bind (run row27658Orientation.signs 9 0xb5939540905353414031b384547143715071)) = box27658_9_gram149_run0 := by decide +kernel

private theorem box27658_9_gram149_run : box27658_9_gram147_right.bind (run row27658Orientation.signs 9 0xb5939540905353414031b384547143715071) = box27658_9_gram149_run0 :=
  box27658_9_gram149_run0_eq

private def box27658_9_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram149_run0 0 0 0 7 (119025238314279) false).map Grid.toRows)
private def box27658_9_gram149_left : Option (Grid 12) := box27658_9_gram149_leftRows.map Grid.ofRows
private theorem box27658_9_gram149_left_eq : splitChild? row27658Orientation.signs box27658_9_gram149_run0 0 0 0 7 (119025238314279) false = box27658_9_gram149_left := by decide +kernel

private def box27658_9_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram149_run0 0 0 0 7 (119025238314279) true).map Grid.toRows)
private def box27658_9_gram149_right : Option (Grid 12) := box27658_9_gram149_rightRows.map Grid.ofRows
private theorem box27658_9_gram149_right_eq : splitChild? row27658Orientation.signs box27658_9_gram149_run0 0 0 0 7 (119025238314279) true = box27658_9_gram149_right := by decide +kernel

private def box27658_9_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram149_left.bind (run row27658Orientation.signs 10 0xb5939540905353414031b3845273437132707310))).map Grid.toRows)
private def box27658_9_gram150_run0 : Option (Grid 12) := box27658_9_gram150_run0Rows.map Grid.ofRows
private theorem box27658_9_gram150_run0_eq : (box27658_9_gram149_left.bind (run row27658Orientation.signs 10 0xb5939540905353414031b3845273437132707310)) = box27658_9_gram150_run0 := by decide +kernel

private theorem box27658_9_gram150_run : box27658_9_gram149_left.bind (run row27658Orientation.signs 10 0xb5939540905353414031b3845273437132707310) = box27658_9_gram150_run0 :=
  box27658_9_gram150_run0_eq

private def box27658_9_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram150_run0 0 0 1 7 (-83400343134128) false).map Grid.toRows)
private def box27658_9_gram150_left : Option (Grid 12) := box27658_9_gram150_leftRows.map Grid.ofRows
private theorem box27658_9_gram150_left_eq : splitChild? row27658Orientation.signs box27658_9_gram150_run0 0 0 1 7 (-83400343134128) false = box27658_9_gram150_left := by decide +kernel

private def box27658_9_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram150_run0 0 0 1 7 (-83400343134128) true).map Grid.toRows)
private def box27658_9_gram150_right : Option (Grid 12) := box27658_9_gram150_rightRows.map Grid.ofRows
private theorem box27658_9_gram150_right_eq : splitChild? row27658Orientation.signs box27658_9_gram150_run0 0 0 1 7 (-83400343134128) true = box27658_9_gram150_right := by decide +kernel

private def box27658_9_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram150_left.bind (run row27658Orientation.signs 28 0x956292709740954065bab5a6b6a5b695b59352739053653253414031954065bab695b3846573527390537632547143715071407132707310))).map Grid.toRows)
private def box27658_9_gram151_run0 : Option (Grid 12) := box27658_9_gram151_run0Rows.map Grid.ofRows
private theorem box27658_9_gram151_run0_eq : (box27658_9_gram150_left.bind (run row27658Orientation.signs 28 0x956292709740954065bab5a6b6a5b695b59352739053653253414031954065bab695b3846573527390537632547143715071407132707310)) = box27658_9_gram151_run0 := by decide +kernel

private theorem box27658_9_gram151_run : box27658_9_gram150_left.bind (run row27658Orientation.signs 28 0x956292709740954065bab5a6b6a5b695b59352739053653253414031954065bab695b3846573527390537632547143715071407132707310) = box27658_9_gram151_run0 :=
  box27658_9_gram151_run0_eq

def box27658_9_gram151 : Tree 12 := .close 28 0x956292709740954065bab5a6b6a5b695b59352739053653253414031954065bab695b3846573527390537632547143715071407132707310
private theorem box27658_9_gram151_checked : box27658_9_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram150_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram151_run (by decide +kernel)

private def box27658_9_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram150_right.bind (run row27658Orientation.signs 32 0x21755263635265bab5a6b6a5b6956395b5936532954065bab6952174b593527390536532534150414270954065bab695b384507452739053653254714371507140714231327021707310))).map Grid.toRows)
private def box27658_9_gram152_run0 : Option (Grid 12) := box27658_9_gram152_run0Rows.map Grid.ofRows
private theorem box27658_9_gram152_run0_eq : (box27658_9_gram150_right.bind (run row27658Orientation.signs 32 0x21755263635265bab5a6b6a5b6956395b5936532954065bab6952174b593527390536532534150414270954065bab695b384507452739053653254714371507140714231327021707310)) = box27658_9_gram152_run0 := by decide +kernel

private def box27658_9_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram152_run0.bind (run row27658Orientation.signs 5 0x21755263635265bab5a6))).map Grid.toRows)
private def box27658_9_gram152_run32 : Option (Grid 12) := box27658_9_gram152_run32Rows.map Grid.ofRows
private theorem box27658_9_gram152_run32_eq : (box27658_9_gram152_run0.bind (run row27658Orientation.signs 5 0x21755263635265bab5a6)) = box27658_9_gram152_run32 := by decide +kernel

private theorem box27658_9_gram152_run : box27658_9_gram150_right.bind (run row27658Orientation.signs 37 0x21755263635265bab5a6b6a5b6956395b5936532954065bab6952174b593527390536532534150414270954065bab695b384507452739053653254714371507140714231327021707310) = box27658_9_gram152_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x21755263635265bab5a6b6a5b6956395b5936532954065bab6952174b593527390536532534150414270954065bab695b384507452739053653254714371507140714231327021707310 box27658_9_gram152_run0_eq (box27658_9_gram152_run32_eq)

def box27658_9_gram152 : Tree 12 := .close 37 0x21755263635265bab5a6b6a5b6956395b5936532954065bab6952174b593527390536532534150414270954065bab695b384507452739053653254714371507140714231327021707310
private theorem box27658_9_gram152_checked : box27658_9_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram150_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram152_run (by decide +kernel)

def box27658_9_gram150 : Tree 12 := .split 10 0xb5939540905353414031b3845273437132707310 1 7 (-83400343134128) box27658_9_gram151 box27658_9_gram152
private theorem box27658_9_gram150_checked : box27658_9_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram149_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram150_run box27658_9_gram150_left_eq box27658_9_gram150_right_eq box27658_9_gram151_checked box27658_9_gram152_checked

private def box27658_9_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram149_right.bind (run row27658Orientation.signs 26 0x965395625362635265bab5a6b6a5b695b5935273925365325341954065bab695b384657352739053763243715071407132707310))).map Grid.toRows)
private def box27658_9_gram153_run0 : Option (Grid 12) := box27658_9_gram153_run0Rows.map Grid.ofRows
private theorem box27658_9_gram153_run0_eq : (box27658_9_gram149_right.bind (run row27658Orientation.signs 26 0x965395625362635265bab5a6b6a5b695b5935273925365325341954065bab695b384657352739053763243715071407132707310)) = box27658_9_gram153_run0 := by decide +kernel

private theorem box27658_9_gram153_run : box27658_9_gram149_right.bind (run row27658Orientation.signs 26 0x965395625362635265bab5a6b6a5b695b5935273925365325341954065bab695b384657352739053763243715071407132707310) = box27658_9_gram153_run0 :=
  box27658_9_gram153_run0_eq

def box27658_9_gram153 : Tree 12 := .close 26 0x965395625362635265bab5a6b6a5b695b5935273925365325341954065bab695b384657352739053763243715071407132707310
private theorem box27658_9_gram153_checked : box27658_9_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram149_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram153_run (by decide +kernel)

def box27658_9_gram149 : Tree 12 := .split 9 0xb5939540905353414031b384547143715071 0 7 (119025238314279) box27658_9_gram150 box27658_9_gram153
private theorem box27658_9_gram149_checked : box27658_9_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram147_right = true :=
  Tree.checkToFrom_split_eq box27658_9_gram149_run box27658_9_gram149_left_eq box27658_9_gram149_right_eq box27658_9_gram150_checked box27658_9_gram153_checked

def box27658_9_gram147 : Tree 12 := .split 4 0x9540403143717310 1 7 (-86261435337567) box27658_9_gram148 box27658_9_gram149
private theorem box27658_9_gram147_checked : box27658_9_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram146_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram147_run box27658_9_gram147_left_eq box27658_9_gram147_right_eq box27658_9_gram148_checked box27658_9_gram149_checked

private def box27658_9_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram146_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_9_gram154_run0 : Option (Grid 12) := box27658_9_gram154_run0Rows.map Grid.ofRows
private theorem box27658_9_gram154_run0_eq : (box27658_9_gram146_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_9_gram154_run0 := by decide +kernel

private theorem box27658_9_gram154_run : box27658_9_gram146_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_9_gram154_run0 :=
  box27658_9_gram154_run0_eq

def box27658_9_gram154 : Tree 12 := .close 1 0x7210
private theorem box27658_9_gram154_checked : box27658_9_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram146_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram154_run (by decide +kernel)

def box27658_9_gram146 : Tree 12 := .split 3 0x435054715071 0 7 (124633301410354) box27658_9_gram147 box27658_9_gram154
theorem box27658_9_gram146_checked : box27658_9_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram145_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram146_run box27658_9_gram146_left_eq box27658_9_gram146_right_eq box27658_9_gram147_checked box27658_9_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
