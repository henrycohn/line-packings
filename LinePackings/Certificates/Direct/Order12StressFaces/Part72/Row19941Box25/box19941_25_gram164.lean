module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram164_run : box19941_25_gram163_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram163_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram163_left

private def box19941_25_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram163_left 0 0 1 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram164_left : Option (Grid 12) := box19941_25_gram164_leftRows.map Grid.ofRows
private theorem box19941_25_gram164_left_eq : splitChild? row19941Orientation.signs box19941_25_gram163_left 0 0 1 11 (95180821442663) false = box19941_25_gram164_left := by decide +kernel

private def box19941_25_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram163_left 0 0 1 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram164_right : Option (Grid 12) := box19941_25_gram164_rightRows.map Grid.ofRows
private theorem box19941_25_gram164_right_eq : splitChild? row19941Orientation.signs box19941_25_gram163_left 0 0 1 11 (95180821442663) true = box19941_25_gram164_right := by decide +kernel

private def box19941_25_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram164_left.bind (run row19941Orientation.signs 2 0xb731b031))).map Grid.toRows)
private def box19941_25_gram165_run0 : Option (Grid 12) := box19941_25_gram165_run0Rows.map Grid.ofRows
private theorem box19941_25_gram165_run0_eq : (box19941_25_gram164_left.bind (run row19941Orientation.signs 2 0xb731b031)) = box19941_25_gram165_run0 := by decide +kernel

private theorem box19941_25_gram165_run : box19941_25_gram164_left.bind (run row19941Orientation.signs 2 0xb731b031) = box19941_25_gram165_run0 :=
  box19941_25_gram165_run0_eq

private def box19941_25_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram165_run0 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram165_left : Option (Grid 12) := box19941_25_gram165_leftRows.map Grid.ofRows
private theorem box19941_25_gram165_left_eq : splitChild? row19941Orientation.signs box19941_25_gram165_run0 0 0 4 11 (49816930048273) false = box19941_25_gram165_left := by decide +kernel

private def box19941_25_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram165_run0 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram165_right : Option (Grid 12) := box19941_25_gram165_rightRows.map Grid.ofRows
private theorem box19941_25_gram165_right_eq : splitChild? row19941Orientation.signs box19941_25_gram165_run0 0 0 4 11 (49816930048273) true = box19941_25_gram165_right := by decide +kernel

private def box19941_25_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram165_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram166_run0 : Option (Grid 12) := box19941_25_gram166_run0Rows.map Grid.ofRows
private theorem box19941_25_gram166_run0_eq : (box19941_25_gram165_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram166_run0 := by decide +kernel

private theorem box19941_25_gram166_run : box19941_25_gram165_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram166_run0 :=
  box19941_25_gram166_run0_eq

private def box19941_25_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram166_run0 0 0 3 11 (-131899996511537) false).map Grid.toRows)
private def box19941_25_gram166_left : Option (Grid 12) := box19941_25_gram166_leftRows.map Grid.ofRows
private theorem box19941_25_gram166_left_eq : splitChild? row19941Orientation.signs box19941_25_gram166_run0 0 0 3 11 (-131899996511537) false = box19941_25_gram166_left := by decide +kernel

private def box19941_25_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram166_run0 0 0 3 11 (-131899996511537) true).map Grid.toRows)
private def box19941_25_gram166_right : Option (Grid 12) := box19941_25_gram166_rightRows.map Grid.ofRows
private theorem box19941_25_gram166_right_eq : splitChild? row19941Orientation.signs box19941_25_gram166_run0 0 0 3 11 (-131899996511537) true = box19941_25_gram166_right := by decide +kernel

private def box19941_25_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram166_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram167_run0 : Option (Grid 12) := box19941_25_gram167_run0Rows.map Grid.ofRows
private theorem box19941_25_gram167_run0_eq : (box19941_25_gram166_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram167_run0 := by decide +kernel

private theorem box19941_25_gram167_run : box19941_25_gram166_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram167_run0 :=
  box19941_25_gram167_run0_eq

def box19941_25_gram167 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram167_checked : box19941_25_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram166_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram167_run (by decide +kernel)

private def box19941_25_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram166_right.bind (run row19941Orientation.signs 9 0x657163206120605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_25_gram168_run0 : Option (Grid 12) := box19941_25_gram168_run0Rows.map Grid.ofRows
private theorem box19941_25_gram168_run0_eq : (box19941_25_gram166_right.bind (run row19941Orientation.signs 9 0x657163206120605250b1b073708187b381b3)) = box19941_25_gram168_run0 := by decide +kernel

private theorem box19941_25_gram168_run : box19941_25_gram166_right.bind (run row19941Orientation.signs 9 0x657163206120605250b1b073708187b381b3) = box19941_25_gram168_run0 :=
  box19941_25_gram168_run0_eq

private def box19941_25_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram168_run0 0 0 1 11 (83839848594065) false).map Grid.toRows)
private def box19941_25_gram168_left : Option (Grid 12) := box19941_25_gram168_leftRows.map Grid.ofRows
private theorem box19941_25_gram168_left_eq : splitChild? row19941Orientation.signs box19941_25_gram168_run0 0 0 1 11 (83839848594065) false = box19941_25_gram168_left := by decide +kernel

private def box19941_25_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram168_run0 0 0 1 11 (83839848594065) true).map Grid.toRows)
private def box19941_25_gram168_right : Option (Grid 12) := box19941_25_gram168_rightRows.map Grid.ofRows
private theorem box19941_25_gram168_right_eq : splitChild? row19941Orientation.signs box19941_25_gram168_run0 0 0 1 11 (83839848594065) true = box19941_25_gram168_right := by decide +kernel

private def box19941_25_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram168_left.bind (run row19941Orientation.signs 13 0xa8b36532a3416320a2b5a5b4b652605243b150b1b251b051b731))).map Grid.toRows)
private def box19941_25_gram169_run0 : Option (Grid 12) := box19941_25_gram169_run0Rows.map Grid.ofRows
private theorem box19941_25_gram169_run0_eq : (box19941_25_gram168_left.bind (run row19941Orientation.signs 13 0xa8b36532a3416320a2b5a5b4b652605243b150b1b251b051b731)) = box19941_25_gram169_run0 := by decide +kernel

private theorem box19941_25_gram169_run : box19941_25_gram168_left.bind (run row19941Orientation.signs 13 0xa8b36532a3416320a2b5a5b4b652605243b150b1b251b051b731) = box19941_25_gram169_run0 :=
  box19941_25_gram169_run0_eq

private def box19941_25_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram169_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram169_left : Option (Grid 12) := box19941_25_gram169_leftRows.map Grid.ofRows
private theorem box19941_25_gram169_left_eq : splitChild? row19941Orientation.signs box19941_25_gram169_run0 0 0 4 11 (38475957199675) false = box19941_25_gram169_left := by decide +kernel

private def box19941_25_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram169_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram169_right : Option (Grid 12) := box19941_25_gram169_rightRows.map Grid.ofRows
private theorem box19941_25_gram169_right_eq : splitChild? row19941Orientation.signs box19941_25_gram169_run0 0 0 4 11 (38475957199675) true = box19941_25_gram169_right := by decide +kernel

private def box19941_25_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram169_left.bind (run row19941Orientation.signs 32 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341a031403184b064b02130321043bab6a7a8b3a1b3a0b3b7a380a32153a0436052b671a671a051b341a3415341b04150414031612043baa5b4a3b4a1b454b143b1))).map Grid.toRows)
private def box19941_25_gram170_run0 : Option (Grid 12) := box19941_25_gram170_run0Rows.map Grid.ofRows
private theorem box19941_25_gram170_run0_eq : (box19941_25_gram169_left.bind (run row19941Orientation.signs 32 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341a031403184b064b02130321043bab6a7a8b3a1b3a0b3b7a380a32153a0436052b671a671a051b341a3415341b04150414031612043baa5b4a3b4a1b454b143b1)) = box19941_25_gram170_run0 := by decide +kernel

private def box19941_25_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram170_run0.bind (run row19941Orientation.signs 30 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341))).map Grid.toRows)
private def box19941_25_gram170_run32 : Option (Grid 12) := box19941_25_gram170_run32Rows.map Grid.ofRows
private theorem box19941_25_gram170_run32_eq : (box19941_25_gram170_run0.bind (run row19941Orientation.signs 30 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341)) = box19941_25_gram170_run32 := by decide +kernel

private theorem box19941_25_gram170_run : box19941_25_gram169_left.bind (run row19941Orientation.signs 62 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341a031403184b064b02130321043bab6a7a8b3a1b3a0b3b7a380a32153a0436052b671a671a051b341a3415341b04150414031612043baa5b4a3b4a1b454b143b1) = box19941_25_gram170_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341a031403184b064b02130321043bab6a7a8b3a1b3a0b3b7a380a32153a0436052b671a671a051b341a3415341b04150414031612043baa5b4a3b4a1b454b143b1 box19941_25_gram170_run0_eq (box19941_25_gram170_run32_eq)

def box19941_25_gram170 : Tree 12 := .close 62 0x809480a390626052653263519231a03190315031403184b061802130321043ba60b4869493849184a8b3a1b381b3a0b381a3b0a380a32153b3415341a031403184b064b02130321043bab6a7a8b3a1b3a0b3b7a380a32153a0436052b671a671a051b341a3415341b04150414031612043baa5b4a3b4a1b454b143b1
private theorem box19941_25_gram170_checked : box19941_25_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram169_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram170_run (by decide +kernel)

private def box19941_25_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram169_right.bind (run row19941Orientation.signs 8 0x84b0a051a341403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_25_gram171_run0 : Option (Grid 12) := box19941_25_gram171_run0Rows.map Grid.ofRows
private theorem box19941_25_gram171_run0_eq : (box19941_25_gram169_right.bind (run row19941Orientation.signs 8 0x84b0a051a341403143baa5b4a1b454b1)) = box19941_25_gram171_run0 := by decide +kernel

private theorem box19941_25_gram171_run : box19941_25_gram169_right.bind (run row19941Orientation.signs 8 0x84b0a051a341403143baa5b4a1b454b1) = box19941_25_gram171_run0 :=
  box19941_25_gram171_run0_eq

private def box19941_25_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram171_run0 0 0 3 11 (-124881381825698) false).map Grid.toRows)
private def box19941_25_gram171_left : Option (Grid 12) := box19941_25_gram171_leftRows.map Grid.ofRows
private theorem box19941_25_gram171_left_eq : splitChild? row19941Orientation.signs box19941_25_gram171_run0 0 0 3 11 (-124881381825698) false = box19941_25_gram171_left := by decide +kernel

private def box19941_25_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram171_run0 0 0 3 11 (-124881381825698) true).map Grid.toRows)
private def box19941_25_gram171_right : Option (Grid 12) := box19941_25_gram171_rightRows.map Grid.ofRows
private theorem box19941_25_gram171_right_eq : splitChild? row19941Orientation.signs box19941_25_gram171_run0 0 0 3 11 (-124881381825698) true = box19941_25_gram171_right := by decide +kernel

private def box19941_25_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram171_left.bind (run row19941Orientation.signs 32 0x809480a3906292b1403184b0b980b9402130321043ba9076b26560b49184a8b3817380732153605250b19781b671a3419041403184b064b0918487b381b371b370b380a3b073a3b153b143b1a0b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram172_run0 : Option (Grid 12) := box19941_25_gram172_run0Rows.map Grid.ofRows
private theorem box19941_25_gram172_run0_eq : (box19941_25_gram171_left.bind (run row19941Orientation.signs 32 0x809480a3906292b1403184b0b980b9402130321043ba9076b26560b49184a8b3817380732153605250b19781b671a3419041403184b064b0918487b381b371b370b380a3b073a3b153b143b1a0b1b671b731b031)) = box19941_25_gram172_run0 := by decide +kernel

private def box19941_25_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram172_run0.bind (run row19941Orientation.signs 10 0x809480a3906292b1403184b0b980b94021303210))).map Grid.toRows)
private def box19941_25_gram172_run32 : Option (Grid 12) := box19941_25_gram172_run32Rows.map Grid.ofRows
private theorem box19941_25_gram172_run32_eq : (box19941_25_gram172_run0.bind (run row19941Orientation.signs 10 0x809480a3906292b1403184b0b980b94021303210)) = box19941_25_gram172_run32 := by decide +kernel

private theorem box19941_25_gram172_run : box19941_25_gram171_left.bind (run row19941Orientation.signs 42 0x809480a3906292b1403184b0b980b9402130321043ba9076b26560b49184a8b3817380732153605250b19781b671a3419041403184b064b0918487b381b371b370b380a3b073a3b153b143b1a0b1b671b731b031) = box19941_25_gram172_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x809480a3906292b1403184b0b980b9402130321043ba9076b26560b49184a8b3817380732153605250b19781b671a3419041403184b064b0918487b381b371b370b380a3b073a3b153b143b1a0b1b671b731b031 box19941_25_gram172_run0_eq (box19941_25_gram172_run32_eq)

def box19941_25_gram172 : Tree 12 := .close 42 0x809480a3906292b1403184b0b980b9402130321043ba9076b26560b49184a8b3817380732153605250b19781b671a3419041403184b064b0918487b381b371b370b380a3b073a3b153b143b1a0b1b671b731b031
private theorem box19941_25_gram172_checked : box19941_25_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram172_run (by decide +kernel)

private def box19941_25_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram171_right.bind (run row19941Orientation.signs 19 0xb6a780a371838173a051a6306320a0b460b4605250b1b671403143baa8b387b381b370b3b073))).map Grid.toRows)
private def box19941_25_gram173_run0 : Option (Grid 12) := box19941_25_gram173_run0Rows.map Grid.ofRows
private theorem box19941_25_gram173_run0_eq : (box19941_25_gram171_right.bind (run row19941Orientation.signs 19 0xb6a780a371838173a051a6306320a0b460b4605250b1b671403143baa8b387b381b370b3b073)) = box19941_25_gram173_run0 := by decide +kernel

private theorem box19941_25_gram173_run : box19941_25_gram171_right.bind (run row19941Orientation.signs 19 0xb6a780a371838173a051a6306320a0b460b4605250b1b671403143baa8b387b381b370b3b073) = box19941_25_gram173_run0 :=
  box19941_25_gram173_run0_eq

private def box19941_25_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram173_run0 0 0 4 11 (44146443623974) false).map Grid.toRows)
private def box19941_25_gram173_left : Option (Grid 12) := box19941_25_gram173_leftRows.map Grid.ofRows
private theorem box19941_25_gram173_left_eq : splitChild? row19941Orientation.signs box19941_25_gram173_run0 0 0 4 11 (44146443623974) false = box19941_25_gram173_left := by decide +kernel

private def box19941_25_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram173_run0 0 0 4 11 (44146443623974) true).map Grid.toRows)
private def box19941_25_gram173_right : Option (Grid 12) := box19941_25_gram173_rightRows.map Grid.ofRows
private theorem box19941_25_gram173_right_eq : splitChild? row19941Orientation.signs box19941_25_gram173_run0 0 0 4 11 (44146443623974) true = box19941_25_gram173_right := by decide +kernel

private def box19941_25_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram173_left.bind (run row19941Orientation.signs 32 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940213032109076a0b460b493849084a8b3b2a3b0a380a3a253215360529781a051a341534190415041403143baa5b4a3b4a1b4918454b143b1b67184b064b06120))).map Grid.toRows)
private def box19941_25_gram174_run0 : Option (Grid 12) := box19941_25_gram174_run0Rows.map Grid.ofRows
private theorem box19941_25_gram174_run0_eq : (box19941_25_gram173_left.bind (run row19941Orientation.signs 32 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940213032109076a0b460b493849084a8b3b2a3b0a380a3a253215360529781a051a341534190415041403143baa5b4a3b4a1b4918454b143b1b67184b064b06120)) = box19941_25_gram174_run0 := by decide +kernel

private def box19941_25_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram174_run0.bind (run row19941Orientation.signs 18 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940))).map Grid.toRows)
private def box19941_25_gram174_run32 : Option (Grid 12) := box19941_25_gram174_run32Rows.map Grid.ofRows
private theorem box19941_25_gram174_run32_eq : (box19941_25_gram174_run0.bind (run row19941Orientation.signs 18 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940)) = box19941_25_gram174_run32 := by decide +kernel

private theorem box19941_25_gram174_run : box19941_25_gram173_left.bind (run row19941Orientation.signs 50 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940213032109076a0b460b493849084a8b3b2a3b0a380a3a253215360529781a051a341534190415041403143baa5b4a3b4a1b4918454b143b1b67184b064b06120) = box19941_25_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940213032109076a0b460b493849084a8b3b2a3b0a380a3a253215360529781a051a341534190415041403143baa5b4a3b4a1b4918454b143b1b67184b064b06120 box19941_25_gram174_run0_eq (box19941_25_gram174_run32_eq)

def box19941_25_gram174 : Tree 12 := .close 50 0x908490626052653284b092a08490a940b05480a390625062605292b192315031b980b940213032109076a0b460b493849084a8b3b2a3b0a380a3a253215360529781a051a341534190415041403143baa5b4a3b4a1b4918454b143b1b67184b064b06120
private theorem box19941_25_gram174_checked : box19941_25_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram174_run (by decide +kernel)

private def box19941_25_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram173_right.bind (run row19941Orientation.signs 32 0x8094906284b092a0a940906292b1a051b980b9409076b265b05450626532978160b49184908484b0b680869480a3403184b064b043bab6a7a8b380a3a253b671a051a3419041a6306120a5b4a1b4a0b460b4918484b0))).map Grid.toRows)
private def box19941_25_gram175_run0 : Option (Grid 12) := box19941_25_gram175_run0Rows.map Grid.ofRows
private theorem box19941_25_gram175_run0_eq : (box19941_25_gram173_right.bind (run row19941Orientation.signs 32 0x8094906284b092a0a940906292b1a051b980b9409076b265b05450626532978160b49184908484b0b680869480a3403184b064b043bab6a7a8b380a3a253b671a051a3419041a6306120a5b4a1b4a0b460b4918484b0)) = box19941_25_gram175_run0 := by decide +kernel

private def box19941_25_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram175_run0.bind (run row19941Orientation.signs 11 0x8094906284b092a0a940906292b1a051b980b9409076))).map Grid.toRows)
private def box19941_25_gram175_run32 : Option (Grid 12) := box19941_25_gram175_run32Rows.map Grid.ofRows
private theorem box19941_25_gram175_run32_eq : (box19941_25_gram175_run0.bind (run row19941Orientation.signs 11 0x8094906284b092a0a940906292b1a051b980b9409076)) = box19941_25_gram175_run32 := by decide +kernel

private theorem box19941_25_gram175_run : box19941_25_gram173_right.bind (run row19941Orientation.signs 43 0x8094906284b092a0a940906292b1a051b980b9409076b265b05450626532978160b49184908484b0b680869480a3403184b064b043bab6a7a8b380a3a253b671a051a3419041a6306120a5b4a1b4a0b460b4918484b0) = box19941_25_gram175_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x8094906284b092a0a940906292b1a051b980b9409076b265b05450626532978160b49184908484b0b680869480a3403184b064b043bab6a7a8b380a3a253b671a051a3419041a6306120a5b4a1b4a0b460b4918484b0 box19941_25_gram175_run0_eq (box19941_25_gram175_run32_eq)

def box19941_25_gram175 : Tree 12 := .close 43 0x8094906284b092a0a940906292b1a051b980b9409076b265b05450626532978160b49184908484b0b680869480a3403184b064b043bab6a7a8b380a3a253b671a051a3419041a6306120a5b4a1b4a0b460b4918484b0
private theorem box19941_25_gram175_checked : box19941_25_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram175_run (by decide +kernel)

def box19941_25_gram173 : Tree 12 := .split 19 0xb6a780a371838173a051a6306320a0b460b4605250b1b671403143baa8b387b381b370b3b073 4 11 (44146443623974) box19941_25_gram174 box19941_25_gram175
private theorem box19941_25_gram173_checked : box19941_25_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram173_run box19941_25_gram173_left_eq box19941_25_gram173_right_eq box19941_25_gram174_checked box19941_25_gram175_checked

def box19941_25_gram171 : Tree 12 := .split 8 0x84b0a051a341403143baa5b4a1b454b1 3 11 (-124881381825698) box19941_25_gram172 box19941_25_gram173
private theorem box19941_25_gram171_checked : box19941_25_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram171_run box19941_25_gram171_left_eq box19941_25_gram171_right_eq box19941_25_gram172_checked box19941_25_gram173_checked

def box19941_25_gram169 : Tree 12 := .split 13 0xa8b36532a3416320a2b5a5b4b652605243b150b1b251b051b731 4 11 (38475957199675) box19941_25_gram170 box19941_25_gram171
private theorem box19941_25_gram169_checked : box19941_25_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram168_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram169_run box19941_25_gram169_left_eq box19941_25_gram169_right_eq box19941_25_gram170_checked box19941_25_gram171_checked

private def box19941_25_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram168_right.bind (run row19941Orientation.signs 32 0xb630b6a763a7637575b4b7a374a360a3a043536265326032a051b341a341a531b031a6306320321043baa1b4a0b42153a0436052653254b1a3b153b143b150b1))).map Grid.toRows)
private def box19941_25_gram176_run0 : Option (Grid 12) := box19941_25_gram176_run0Rows.map Grid.ofRows
private theorem box19941_25_gram176_run0_eq : (box19941_25_gram168_right.bind (run row19941Orientation.signs 32 0xb630b6a763a7637575b4b7a374a360a3a043536265326032a051b341a341a531b031a6306320321043baa1b4a0b42153a0436052653254b1a3b153b143b150b1)) = box19941_25_gram176_run0 := by decide +kernel

private theorem box19941_25_gram176_run : box19941_25_gram168_right.bind (run row19941Orientation.signs 32 0xb630b6a763a7637575b4b7a374a360a3a043536265326032a051b341a341a531b031a6306320321043baa1b4a0b42153a0436052653254b1a3b153b143b150b1) = box19941_25_gram176_run0 :=
  box19941_25_gram176_run0_eq

def box19941_25_gram176 : Tree 12 := .close 32 0xb630b6a763a7637575b4b7a374a360a3a043536265326032a051b341a341a531b031a6306320321043baa1b4a0b42153a0436052653254b1a3b153b143b150b1
private theorem box19941_25_gram176_checked : box19941_25_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram168_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram176_run (by decide +kernel)

def box19941_25_gram168 : Tree 12 := .split 9 0x657163206120605250b1b073708187b381b3 1 11 (83839848594065) box19941_25_gram169 box19941_25_gram176
private theorem box19941_25_gram168_checked : box19941_25_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram166_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram168_run box19941_25_gram168_left_eq box19941_25_gram168_right_eq box19941_25_gram169_checked box19941_25_gram176_checked

def box19941_25_gram166 : Tree 12 := .split 1 0xa1b4 3 11 (-131899996511537) box19941_25_gram167 box19941_25_gram168
private theorem box19941_25_gram166_checked : box19941_25_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram165_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram166_run box19941_25_gram166_left_eq box19941_25_gram166_right_eq box19941_25_gram167_checked box19941_25_gram168_checked

private def box19941_25_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram165_right.bind (run row19941Orientation.signs 8 0x84b0b0737081b34187b381b343b1b341))).map Grid.toRows)
private def box19941_25_gram177_run0 : Option (Grid 12) := box19941_25_gram177_run0Rows.map Grid.ofRows
private theorem box19941_25_gram177_run0_eq : (box19941_25_gram165_right.bind (run row19941Orientation.signs 8 0x84b0b0737081b34187b381b343b1b341)) = box19941_25_gram177_run0 := by decide +kernel

private theorem box19941_25_gram177_run : box19941_25_gram165_right.bind (run row19941Orientation.signs 8 0x84b0b0737081b34187b381b343b1b341) = box19941_25_gram177_run0 :=
  box19941_25_gram177_run0_eq

private def box19941_25_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram177_run0 0 0 1 11 (83839848594065) false).map Grid.toRows)
private def box19941_25_gram177_left : Option (Grid 12) := box19941_25_gram177_leftRows.map Grid.ofRows
private theorem box19941_25_gram177_left_eq : splitChild? row19941Orientation.signs box19941_25_gram177_run0 0 0 1 11 (83839848594065) false = box19941_25_gram177_left := by decide +kernel

private def box19941_25_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram177_run0 0 0 1 11 (83839848594065) true).map Grid.toRows)
private def box19941_25_gram177_right : Option (Grid 12) := box19941_25_gram177_rightRows.map Grid.ofRows
private theorem box19941_25_gram177_right_eq : splitChild? row19941Orientation.signs box19941_25_gram177_run0 0 0 1 11 (83839848594065) true = box19941_25_gram177_right := by decide +kernel

private def box19941_25_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram177_left.bind (run row19941Orientation.signs 24 0x6052653250b16320b073605250b1b34170b487b3b073615365714351b341612074ba605254b143b150b140b1b051b731))).map Grid.toRows)
private def box19941_25_gram178_run0 : Option (Grid 12) := box19941_25_gram178_run0Rows.map Grid.ofRows
private theorem box19941_25_gram178_run0_eq : (box19941_25_gram177_left.bind (run row19941Orientation.signs 24 0x6052653250b16320b073605250b1b34170b487b3b073615365714351b341612074ba605254b143b150b140b1b051b731)) = box19941_25_gram178_run0 := by decide +kernel

private theorem box19941_25_gram178_run : box19941_25_gram177_left.bind (run row19941Orientation.signs 24 0x6052653250b16320b073605250b1b34170b487b3b073615365714351b341612074ba605254b143b150b140b1b051b731) = box19941_25_gram178_run0 :=
  box19941_25_gram178_run0_eq

private def box19941_25_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram178_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram178_left : Option (Grid 12) := box19941_25_gram178_leftRows.map Grid.ofRows
private theorem box19941_25_gram178_left_eq : splitChild? row19941Orientation.signs box19941_25_gram178_run0 0 0 4 11 (61157902896870) false = box19941_25_gram178_left := by decide +kernel

private def box19941_25_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram178_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram178_right : Option (Grid 12) := box19941_25_gram178_rightRows.map Grid.ofRows
private theorem box19941_25_gram178_right_eq : splitChild? row19941Orientation.signs box19941_25_gram178_run0 0 0 4 11 (61157902896870) true = box19941_25_gram178_right := by decide +kernel

private def box19941_25_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram178_left.bind (run row19941Orientation.signs 22 0x61b460b4605264b150b1b671b6a78173b073a6536532b341a34184b06320612043baa5b4a1b454b143b140b1))).map Grid.toRows)
private def box19941_25_gram179_run0 : Option (Grid 12) := box19941_25_gram179_run0Rows.map Grid.ofRows
private theorem box19941_25_gram179_run0_eq : (box19941_25_gram178_left.bind (run row19941Orientation.signs 22 0x61b460b4605264b150b1b671b6a78173b073a6536532b341a34184b06320612043baa5b4a1b454b143b140b1)) = box19941_25_gram179_run0 := by decide +kernel

private theorem box19941_25_gram179_run : box19941_25_gram178_left.bind (run row19941Orientation.signs 22 0x61b460b4605264b150b1b671b6a78173b073a6536532b341a34184b06320612043baa5b4a1b454b143b140b1) = box19941_25_gram179_run0 :=
  box19941_25_gram179_run0_eq

private def box19941_25_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram179_run0 0 0 3 11 (-125445303441925) false).map Grid.toRows)
private def box19941_25_gram179_left : Option (Grid 12) := box19941_25_gram179_leftRows.map Grid.ofRows
private theorem box19941_25_gram179_left_eq : splitChild? row19941Orientation.signs box19941_25_gram179_run0 0 0 3 11 (-125445303441925) false = box19941_25_gram179_left := by decide +kernel

private def box19941_25_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram179_run0 0 0 3 11 (-125445303441925) true).map Grid.toRows)
private def box19941_25_gram179_right : Option (Grid 12) := box19941_25_gram179_rightRows.map Grid.ofRows
private theorem box19941_25_gram179_right_eq : splitChild? row19941Orientation.signs box19941_25_gram179_run0 0 0 3 11 (-125445303441925) true = box19941_25_gram179_right := by decide +kernel

private def box19941_25_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram179_left.bind (run row19941Orientation.signs 32 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b043b021306120321074ba71bab6a7918487b381b370b3b0732153a6b153b1b671b731b0316120))).map Grid.toRows)
private def box19941_25_gram180_run0 : Option (Grid 12) := box19941_25_gram180_run0Rows.map Grid.ofRows
private theorem box19941_25_gram180_run0_eq : (box19941_25_gram179_left.bind (run row19941Orientation.signs 32 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b043b021306120321074ba71bab6a7918487b381b370b3b0732153a6b153b1b671b731b0316120)) = box19941_25_gram180_run0 := by decide +kernel

private def box19941_25_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram180_run0.bind (run row19941Orientation.signs 16 0x809480739062605250b140b192719761726184b021306120321061b460b49174))).map Grid.toRows)
private def box19941_25_gram180_run32 : Option (Grid 12) := box19941_25_gram180_run32Rows.map Grid.ofRows
private theorem box19941_25_gram180_run32_eq : (box19941_25_gram180_run0.bind (run row19941Orientation.signs 16 0x809480739062605250b140b192719761726184b021306120321061b460b49174)) = box19941_25_gram180_run32 := by decide +kernel

private theorem box19941_25_gram180_run : box19941_25_gram179_left.bind (run row19941Orientation.signs 48 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b043b021306120321074ba71bab6a7918487b381b370b3b0732153a6b153b1b671b731b0316120) = box19941_25_gram180_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b043b021306120321074ba71bab6a7918487b381b370b3b0732153a6b153b1b671b731b0316120 box19941_25_gram180_run0_eq (box19941_25_gram180_run32_eq)

def box19941_25_gram180 : Tree 12 := .close 48 0x809480739062605250b140b192719761726184b021306120321061b460b4917487b37183b073807372532153605250b140b19781b671b34164b043b021306120321074ba71bab6a7918487b381b370b3b0732153a6b153b1b671b731b0316120
private theorem box19941_25_gram180_checked : box19941_25_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram180_run (by decide +kernel)

private def box19941_25_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram179_right.bind (run row19941Orientation.signs 29 0xb6a761b464b1a6306120b6a761b460b464b1b671a630612060b4a05184b0632081738073605264b150b140b1b67187b381b370b3b073a3b16120))).map Grid.toRows)
private def box19941_25_gram181_run0 : Option (Grid 12) := box19941_25_gram181_run0Rows.map Grid.ofRows
private theorem box19941_25_gram181_run0_eq : (box19941_25_gram179_right.bind (run row19941Orientation.signs 29 0xb6a761b464b1a6306120b6a761b460b464b1b671a630612060b4a05184b0632081738073605264b150b140b1b67187b381b370b3b073a3b16120)) = box19941_25_gram181_run0 := by decide +kernel

private theorem box19941_25_gram181_run : box19941_25_gram179_right.bind (run row19941Orientation.signs 29 0xb6a761b464b1a6306120b6a761b460b464b1b671a630612060b4a05184b0632081738073605264b150b140b1b67187b381b370b3b073a3b16120) = box19941_25_gram181_run0 :=
  box19941_25_gram181_run0_eq

private def box19941_25_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram181_run0 0 0 1 11 (78169362169766) false).map Grid.toRows)
private def box19941_25_gram181_left : Option (Grid 12) := box19941_25_gram181_leftRows.map Grid.ofRows
private theorem box19941_25_gram181_left_eq : splitChild? row19941Orientation.signs box19941_25_gram181_run0 0 0 1 11 (78169362169766) false = box19941_25_gram181_left := by decide +kernel

private def box19941_25_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram181_run0 0 0 1 11 (78169362169766) true).map Grid.toRows)
private def box19941_25_gram181_right : Option (Grid 12) := box19941_25_gram181_rightRows.map Grid.ofRows
private theorem box19941_25_gram181_right_eq : splitChild? row19941Orientation.signs box19941_25_gram181_run0 0 0 1 11 (78169362169766) true = box19941_25_gram181_right := by decide +kernel

private def box19941_25_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram181_left.bind (run row19941Orientation.signs 32 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b48694918490846052653264b19781b671904184b06180b6a78694918481738073703184b064b0a630632071bab6a7a1b461b4a0b487b3605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_25_gram182_run0 : Option (Grid 12) := box19941_25_gram182_run0Rows.map Grid.ofRows
private theorem box19941_25_gram182_run0_eq : (box19941_25_gram181_left.bind (run row19941Orientation.signs 32 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b48694918490846052653264b19781b671904184b06180b6a78694918481738073703184b064b0a630632071bab6a7a1b461b4a0b487b3605254b150b140b1b671b251b051b731)) = box19941_25_gram182_run0 := by decide +kernel

private def box19941_25_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram182_run0.bind (run row19941Orientation.signs 32 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b4869491849084))).map Grid.toRows)
private def box19941_25_gram182_run32 : Option (Grid 12) := box19941_25_gram182_run32Rows.map Grid.ofRows
private theorem box19941_25_gram182_run32_eq : (box19941_25_gram182_run0.bind (run row19941Orientation.signs 32 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b4869491849084)) = box19941_25_gram182_run32 := by decide +kernel

private def box19941_25_gram182_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram182_run32.bind (run row19941Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box19941_25_gram182_run64 : Option (Grid 12) := box19941_25_gram182_run64Rows.map Grid.ofRows
private theorem box19941_25_gram182_run64_eq : (box19941_25_gram182_run32.bind (run row19941Orientation.signs 2 0x80949062)) = box19941_25_gram182_run64 := by decide +kernel

private theorem box19941_25_gram182_run : box19941_25_gram181_left.bind (run row19941Orientation.signs 66 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b48694918490846052653264b19781b671904184b06180b6a78694918481738073703184b064b0a630632071bab6a7a1b461b4a0b487b3605254b150b140b1b671b251b051b731) = box19941_25_gram182_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b48694918490846052653264b19781b671904184b06180b6a78694918481738073703184b064b0a630632071bab6a7a1b461b4a0b487b3605254b150b140b1b671b251b051b731 box19941_25_gram182_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b4869491849084 box19941_25_gram182_run32_eq (box19941_25_gram182_run64_eq))

def box19941_25_gram182 : Tree 12 := .close 66 0x80949062605292b184b0b980b9406520b26560b4b0549062506292b1b980b6809076b26560b486946052653264b197816351b6806180b940907661b460b48694918490846052653264b19781b671904184b06180b6a78694918481738073703184b064b0a630632071bab6a7a1b461b4a0b487b3605254b150b140b1b671b251b051b731
private theorem box19941_25_gram182_checked : box19941_25_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram181_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram182_run (by decide +kernel)

private def box19941_25_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram181_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b06180726061b460b486949174817380736052653263b19781b671703184b064b0612074ba71bab6a7a1b460b4918487b381b380b360526532a6b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram183_run0 : Option (Grid 12) := box19941_25_gram183_run0Rows.map Grid.ofRows
private theorem box19941_25_gram183_run0_eq : (box19941_25_gram181_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b06180726061b460b486949174817380736052653263b19781b671703184b064b0612074ba71bab6a7a1b460b4918487b381b380b360526532a6b150b140b1b671b731b031)) = box19941_25_gram183_run0 := by decide +kernel

private def box19941_25_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram183_run0.bind (run row19941Orientation.signs 8 0x8094906292719761726184b061807260))).map Grid.toRows)
private def box19941_25_gram183_run32 : Option (Grid 12) := box19941_25_gram183_run32Rows.map Grid.ofRows
private theorem box19941_25_gram183_run32_eq : (box19941_25_gram183_run0.bind (run row19941Orientation.signs 8 0x8094906292719761726184b061807260)) = box19941_25_gram183_run32 := by decide +kernel

private theorem box19941_25_gram183_run : box19941_25_gram181_right.bind (run row19941Orientation.signs 40 0x8094906292719761726184b06180726061b460b486949174817380736052653263b19781b671703184b064b0612074ba71bab6a7a1b460b4918487b381b380b360526532a6b150b140b1b671b731b031) = box19941_25_gram183_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x8094906292719761726184b06180726061b460b486949174817380736052653263b19781b671703184b064b0612074ba71bab6a7a1b460b4918487b381b380b360526532a6b150b140b1b671b731b031 box19941_25_gram183_run0_eq (box19941_25_gram183_run32_eq)

def box19941_25_gram183 : Tree 12 := .close 40 0x8094906292719761726184b06180726061b460b486949174817380736052653263b19781b671703184b064b0612074ba71bab6a7a1b460b4918487b381b380b360526532a6b150b140b1b671b731b031
private theorem box19941_25_gram183_checked : box19941_25_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram183_run (by decide +kernel)

def box19941_25_gram181 : Tree 12 := .split 29 0xb6a761b464b1a6306120b6a761b460b464b1b671a630612060b4a05184b0632081738073605264b150b140b1b67187b381b370b3b073a3b16120 1 11 (78169362169766) box19941_25_gram182 box19941_25_gram183
private theorem box19941_25_gram181_checked : box19941_25_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram181_run box19941_25_gram181_left_eq box19941_25_gram181_right_eq box19941_25_gram182_checked box19941_25_gram183_checked

def box19941_25_gram179 : Tree 12 := .split 22 0x61b460b4605264b150b1b671b6a78173b073a6536532b341a34184b06320612043baa5b4a1b454b143b140b1 3 11 (-125445303441925) box19941_25_gram180 box19941_25_gram181
private theorem box19941_25_gram179_checked : box19941_25_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram178_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram179_run box19941_25_gram179_left_eq box19941_25_gram179_right_eq box19941_25_gram180_checked box19941_25_gram181_checked

private def box19941_25_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram178_right.bind (run row19941Orientation.signs 27 0x61526532637060b4b671b6a7a6746152653264b1637061b460b464b1b6a78173b671a671703184b0612074ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_25_gram184_run0 : Option (Grid 12) := box19941_25_gram184_run0Rows.map Grid.ofRows
private theorem box19941_25_gram184_run0_eq : (box19941_25_gram178_right.bind (run row19941Orientation.signs 27 0x61526532637060b4b671b6a7a6746152653264b1637061b460b464b1b6a78173b671a671703184b0612074ba71baa5b4a1b454b140b1)) = box19941_25_gram184_run0 := by decide +kernel

private theorem box19941_25_gram184_run : box19941_25_gram178_right.bind (run row19941Orientation.signs 27 0x61526532637060b4b671b6a7a6746152653264b1637061b460b464b1b6a78173b671a671703184b0612074ba71baa5b4a1b454b140b1) = box19941_25_gram184_run0 :=
  box19941_25_gram184_run0_eq

private def box19941_25_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram184_run0 0 0 3 11 (-127950639136741) false).map Grid.toRows)
private def box19941_25_gram184_left : Option (Grid 12) := box19941_25_gram184_leftRows.map Grid.ofRows
private theorem box19941_25_gram184_left_eq : splitChild? row19941Orientation.signs box19941_25_gram184_run0 0 0 3 11 (-127950639136741) false = box19941_25_gram184_left := by decide +kernel

private def box19941_25_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram184_run0 0 0 3 11 (-127950639136741) true).map Grid.toRows)
private def box19941_25_gram184_right : Option (Grid 12) := box19941_25_gram184_rightRows.map Grid.ofRows
private theorem box19941_25_gram184_right_eq : splitChild? row19941Orientation.signs box19941_25_gram184_run0 0 0 3 11 (-127950639136741) true = box19941_25_gram184_right := by decide +kernel

private def box19941_25_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram184_left.bind (run row19941Orientation.signs 32 0x84b08490409890a69076a0b49084a974a96460b3b0738073a65353626052653264b150b19781b3419041403184b063b0321074baa3b7b6a7a0879184a8b387b381b380b3b0732153a6b1a3b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram185_run0 : Option (Grid 12) := box19941_25_gram185_run0Rows.map Grid.ofRows
private theorem box19941_25_gram185_run0_eq : (box19941_25_gram184_left.bind (run row19941Orientation.signs 32 0x84b08490409890a69076a0b49084a974a96460b3b0738073a65353626052653264b150b19781b3419041403184b063b0321074baa3b7b6a7a0879184a8b387b381b380b3b0732153a6b1a3b153b143b1b671b731b031)) = box19941_25_gram185_run0 := by decide +kernel

private def box19941_25_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram185_run0.bind (run row19941Orientation.signs 11 0x84b08490409890a69076a0b49084a974a96460b3b073))).map Grid.toRows)
private def box19941_25_gram185_run32 : Option (Grid 12) := box19941_25_gram185_run32Rows.map Grid.ofRows
private theorem box19941_25_gram185_run32_eq : (box19941_25_gram185_run0.bind (run row19941Orientation.signs 11 0x84b08490409890a69076a0b49084a974a96460b3b073)) = box19941_25_gram185_run32 := by decide +kernel

private theorem box19941_25_gram185_run : box19941_25_gram184_left.bind (run row19941Orientation.signs 43 0x84b08490409890a69076a0b49084a974a96460b3b0738073a65353626052653264b150b19781b3419041403184b063b0321074baa3b7b6a7a0879184a8b387b381b380b3b0732153a6b1a3b153b143b1b671b731b031) = box19941_25_gram185_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x84b08490409890a69076a0b49084a974a96460b3b0738073a65353626052653264b150b19781b3419041403184b063b0321074baa3b7b6a7a0879184a8b387b381b380b3b0732153a6b1a3b153b143b1b671b731b031 box19941_25_gram185_run0_eq (box19941_25_gram185_run32_eq)

def box19941_25_gram185 : Tree 12 := .close 43 0x84b08490409890a69076a0b49084a974a96460b3b0738073a65353626052653264b150b19781b3419041403184b063b0321074baa3b7b6a7a0879184a8b387b381b380b3b0732153a6b1a3b153b143b1b671b731b031
private theorem box19941_25_gram185_checked : box19941_25_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram184_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram185_run (by decide +kernel)

private def box19941_25_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram184_right.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152653264b1b671637061b460b461526532b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1637060b487b381b3b073a3b1b671))).map Grid.toRows)
private def box19941_25_gram186_run0 : Option (Grid 12) := box19941_25_gram186_run0Rows.map Grid.ofRows
private theorem box19941_25_gram186_run0_eq : (box19941_25_gram184_right.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152653264b1b671637061b460b461526532b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1637060b487b381b3b073a3b1b671)) = box19941_25_gram186_run0 := by decide +kernel

private def box19941_25_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram186_run0.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152))).map Grid.toRows)
private def box19941_25_gram186_run32 : Option (Grid 12) := box19941_25_gram186_run32Rows.map Grid.ofRows
private theorem box19941_25_gram186_run32_eq : (box19941_25_gram186_run0.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152)) = box19941_25_gram186_run32 := by decide +kernel

private def box19941_25_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram186_run32.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184))).map Grid.toRows)
private def box19941_25_gram186_run64 : Option (Grid 12) := box19941_25_gram186_run64Rows.map Grid.ofRows
private theorem box19941_25_gram186_run64_eq : (box19941_25_gram186_run32.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184)) = box19941_25_gram186_run64 := by decide +kernel

private def box19941_25_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram186_run64.bind (run row19941Orientation.signs 1 0x4098))).map Grid.toRows)
private def box19941_25_gram186_run96 : Option (Grid 12) := box19941_25_gram186_run96Rows.map Grid.ofRows
private theorem box19941_25_gram186_run96_eq : (box19941_25_gram186_run64.bind (run row19941Orientation.signs 1 0x4098)) = box19941_25_gram186_run96 := by decide +kernel

private theorem box19941_25_gram186_run : box19941_25_gram184_right.bind (run row19941Orientation.signs 97 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152653264b1b671637061b460b461526532b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1637060b487b381b3b073a3b1b671) = box19941_25_gram186_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152653264b1b671637061b460b461526532b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1637060b487b381b3b073a3b1b671 box19941_25_gram186_run0_eq (run_from_eq row19941Orientation.signs 32 33 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152 box19941_25_gram186_run32_eq (run_from_eq row19941Orientation.signs 32 1 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184 box19941_25_gram186_run64_eq (box19941_25_gram186_run96_eq)))

def box19941_25_gram186 : Tree 12 := .close 97 0x40988094906292719761726184b02130321021b5b26561b460b491a49184a964b654b05450626152653264b1b6a1978184b063b02130321021b5b26561b460b49184b6546152653264b1b6a1b05184b063b0506261526532b051637061b460b4b6545062653264b1b6a1637061b460b4b6546152653264b1637061b460b4b6546152653264b1b671637061b460b461526532b6716370b6a760b4a65361526532b671637060b48173807361526052653250b140b1637060b487b381b3b073a3b1b671
private theorem box19941_25_gram186_checked : box19941_25_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram186_run (by decide +kernel)

def box19941_25_gram184 : Tree 12 := .split 27 0x61526532637060b4b671b6a7a6746152653264b1637061b460b464b1b6a78173b671a671703184b0612074ba71baa5b4a1b454b140b1 3 11 (-127950639136741) box19941_25_gram185 box19941_25_gram186
private theorem box19941_25_gram184_checked : box19941_25_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram184_run box19941_25_gram184_left_eq box19941_25_gram184_right_eq box19941_25_gram185_checked box19941_25_gram186_checked

def box19941_25_gram178 : Tree 12 := .split 24 0x6052653250b16320b073605250b1b34170b487b3b073615365714351b341612074ba605254b143b150b140b1b051b731 4 11 (61157902896870) box19941_25_gram179 box19941_25_gram184
private theorem box19941_25_gram178_checked : box19941_25_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram177_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram178_run box19941_25_gram178_left_eq box19941_25_gram178_right_eq box19941_25_gram179_checked box19941_25_gram184_checked

private def box19941_25_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram177_right.bind (run row19941Orientation.signs 32 0x809490626052603292b150b1403184b0b9803210908790769174b0738073215353626052653297812130321074ba63b8918487b384b381b371b370b3215353b143b150b140b1b971b671b251b341b731b231b031))).map Grid.toRows)
private def box19941_25_gram187_run0 : Option (Grid 12) := box19941_25_gram187_run0Rows.map Grid.ofRows
private theorem box19941_25_gram187_run0_eq : (box19941_25_gram177_right.bind (run row19941Orientation.signs 32 0x809490626052603292b150b1403184b0b9803210908790769174b0738073215353626052653297812130321074ba63b8918487b384b381b371b370b3215353b143b150b140b1b971b671b251b341b731b231b031)) = box19941_25_gram187_run0 := by decide +kernel

private def box19941_25_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram187_run0.bind (run row19941Orientation.signs 10 0x809490626052603292b150b1403184b0b9803210))).map Grid.toRows)
private def box19941_25_gram187_run32 : Option (Grid 12) := box19941_25_gram187_run32Rows.map Grid.ofRows
private theorem box19941_25_gram187_run32_eq : (box19941_25_gram187_run0.bind (run row19941Orientation.signs 10 0x809490626052603292b150b1403184b0b9803210)) = box19941_25_gram187_run32 := by decide +kernel

private theorem box19941_25_gram187_run : box19941_25_gram177_right.bind (run row19941Orientation.signs 42 0x809490626052603292b150b1403184b0b9803210908790769174b0738073215353626052653297812130321074ba63b8918487b384b381b371b370b3215353b143b150b140b1b971b671b251b341b731b231b031) = box19941_25_gram187_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x809490626052603292b150b1403184b0b9803210908790769174b0738073215353626052653297812130321074ba63b8918487b384b381b371b370b3215353b143b150b140b1b971b671b251b341b731b231b031 box19941_25_gram187_run0_eq (box19941_25_gram187_run32_eq)

def box19941_25_gram187 : Tree 12 := .close 42 0x809490626052603292b150b1403184b0b9803210908790769174b0738073215353626052653297812130321074ba63b8918487b384b381b371b370b3215353b143b150b140b1b971b671b251b341b731b231b031
private theorem box19941_25_gram187_checked : box19941_25_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram177_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram187_run (by decide +kernel)

def box19941_25_gram177 : Tree 12 := .split 8 0x84b0b0737081b34187b381b343b1b341 1 11 (83839848594065) box19941_25_gram178 box19941_25_gram187
private theorem box19941_25_gram177_checked : box19941_25_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram165_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram177_run box19941_25_gram177_left_eq box19941_25_gram177_right_eq box19941_25_gram178_checked box19941_25_gram187_checked

def box19941_25_gram165 : Tree 12 := .split 2 0xb731b031 4 11 (49816930048273) box19941_25_gram166 box19941_25_gram177
private theorem box19941_25_gram165_checked : box19941_25_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram165_run box19941_25_gram165_left_eq box19941_25_gram165_right_eq box19941_25_gram166_checked box19941_25_gram177_checked

private def box19941_25_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram164_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_25_gram188_run0 : Option (Grid 12) := box19941_25_gram188_run0Rows.map Grid.ofRows
private theorem box19941_25_gram188_run0_eq : (box19941_25_gram164_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_25_gram188_run0 := by decide +kernel

private theorem box19941_25_gram188_run : box19941_25_gram164_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_25_gram188_run0 :=
  box19941_25_gram188_run0_eq

def box19941_25_gram188 : Tree 12 := .close 1 0xb031
private theorem box19941_25_gram188_checked : box19941_25_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram164_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram188_run (by decide +kernel)

def box19941_25_gram164 : Tree 12 := .split 0 0x0 1 11 (95180821442663) box19941_25_gram165 box19941_25_gram188
theorem box19941_25_gram164_checked : box19941_25_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram163_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram164_run box19941_25_gram164_left_eq box19941_25_gram164_right_eq box19941_25_gram165_checked box19941_25_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
