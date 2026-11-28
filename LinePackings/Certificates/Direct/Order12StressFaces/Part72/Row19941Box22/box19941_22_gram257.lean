module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_22_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram256_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
private def box19941_22_gram257_run0 : Option (Grid 12) := box19941_22_gram257_run0Rows.map Grid.ofRows
private theorem box19941_22_gram257_run0_eq : (box19941_22_gram256_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_22_gram257_run0 := by decide +kernel

private theorem box19941_22_gram257_run : box19941_22_gram256_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_22_gram257_run0 :=
  box19941_22_gram257_run0_eq

private def box19941_22_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram257_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram257_left : Option (Grid 12) := box19941_22_gram257_leftRows.map Grid.ofRows
private theorem box19941_22_gram257_left_eq : splitChild? row19941Orientation.signs box19941_22_gram257_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram257_left := by decide +kernel

private def box19941_22_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram257_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram257_right : Option (Grid 12) := box19941_22_gram257_rightRows.map Grid.ofRows
private theorem box19941_22_gram257_right_eq : splitChild? row19941Orientation.signs box19941_22_gram257_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram257_right := by decide +kernel

private theorem box19941_22_gram258_run : box19941_22_gram257_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram257_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram257_left

private def box19941_22_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram257_left 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram258_left : Option (Grid 12) := box19941_22_gram258_leftRows.map Grid.ofRows
private theorem box19941_22_gram258_left_eq : splitChild? row19941Orientation.signs box19941_22_gram257_left 0 0 4 11 (48313523612990) false = box19941_22_gram258_left := by decide +kernel

private def box19941_22_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram257_left 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram258_right : Option (Grid 12) := box19941_22_gram258_rightRows.map Grid.ofRows
private theorem box19941_22_gram258_right_eq : splitChild? row19941Orientation.signs box19941_22_gram257_left 0 0 4 11 (48313523612990) true = box19941_22_gram258_right := by decide +kernel

private def box19941_22_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram258_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_22_gram259_run0 : Option (Grid 12) := box19941_22_gram259_run0Rows.map Grid.ofRows
private theorem box19941_22_gram259_run0_eq : (box19941_22_gram258_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_22_gram259_run0 := by decide +kernel

private theorem box19941_22_gram259_run : box19941_22_gram258_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_22_gram259_run0 :=
  box19941_22_gram259_run0_eq

private def box19941_22_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram259_run0 0 0 1 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram259_left : Option (Grid 12) := box19941_22_gram259_leftRows.map Grid.ofRows
private theorem box19941_22_gram259_left_eq : splitChild? row19941Orientation.signs box19941_22_gram259_run0 0 0 1 11 (82539853424829) false = box19941_22_gram259_left := by decide +kernel

private def box19941_22_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram259_run0 0 0 1 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram259_right : Option (Grid 12) := box19941_22_gram259_rightRows.map Grid.ofRows
private theorem box19941_22_gram259_right_eq : splitChild? row19941Orientation.signs box19941_22_gram259_run0 0 0 1 11 (82539853424829) true = box19941_22_gram259_right := by decide +kernel

private def box19941_22_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram259_left.bind (run row19941Orientation.signs 15 0xb07370b4b7a3a341b0414031743070b443517430a1b4b65254b1b251b051))).map Grid.toRows)
private def box19941_22_gram260_run0 : Option (Grid 12) := box19941_22_gram260_run0Rows.map Grid.ofRows
private theorem box19941_22_gram260_run0_eq : (box19941_22_gram259_left.bind (run row19941Orientation.signs 15 0xb07370b4b7a3a341b0414031743070b443517430a1b4b65254b1b251b051)) = box19941_22_gram260_run0 := by decide +kernel

private theorem box19941_22_gram260_run : box19941_22_gram259_left.bind (run row19941Orientation.signs 15 0xb07370b4b7a3a341b0414031743070b443517430a1b4b65254b1b251b051) = box19941_22_gram260_run0 :=
  box19941_22_gram260_run0_eq

private def box19941_22_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram260_run0 0 0 3 11 (-105357406632723) false).map Grid.toRows)
private def box19941_22_gram260_left : Option (Grid 12) := box19941_22_gram260_leftRows.map Grid.ofRows
private theorem box19941_22_gram260_left_eq : splitChild? row19941Orientation.signs box19941_22_gram260_run0 0 0 3 11 (-105357406632723) false = box19941_22_gram260_left := by decide +kernel

private def box19941_22_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram260_run0 0 0 3 11 (-105357406632723) true).map Grid.toRows)
private def box19941_22_gram260_right : Option (Grid 12) := box19941_22_gram260_rightRows.map Grid.ofRows
private theorem box19941_22_gram260_right_eq : splitChild? row19941Orientation.signs box19941_22_gram260_run0 0 0 3 11 (-105357406632723) true = box19941_22_gram260_right := by decide +kernel

private def box19941_22_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram260_left.bind (run row19941Orientation.signs 32 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4a0b380b360526532a0b150b140b1b671b031b7306320b0736052653270b150b16320b073605270b150b165716120b073a043605250b1708187b381b3b073b731))).map Grid.toRows)
private def box19941_22_gram261_run0 : Option (Grid 12) := box19941_22_gram261_run0Rows.map Grid.ofRows
private theorem box19941_22_gram261_run0_eq : (box19941_22_gram260_left.bind (run row19941Orientation.signs 32 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4a0b380b360526532a0b150b140b1b671b031b7306320b0736052653270b150b16320b073605270b150b165716120b073a043605250b1708187b381b3b073b731)) = box19941_22_gram261_run0 := by decide +kernel

private def box19941_22_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram261_run0.bind (run row19941Orientation.signs 32 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4))).map Grid.toRows)
private def box19941_22_gram261_run32 : Option (Grid 12) := box19941_22_gram261_run32Rows.map Grid.ofRows
private theorem box19941_22_gram261_run32_eq : (box19941_22_gram261_run0.bind (run row19941Orientation.signs 32 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4)) = box19941_22_gram261_run32 := by decide +kernel

private def box19941_22_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram261_run32.bind (run row19941Orientation.signs 6 0x906490626052653290819231))).map Grid.toRows)
private def box19941_22_gram261_run64 : Option (Grid 12) := box19941_22_gram261_run64Rows.map Grid.ofRows
private theorem box19941_22_gram261_run64_eq : (box19941_22_gram261_run32.bind (run row19941Orientation.signs 6 0x906490626052653290819231)) = box19941_22_gram261_run64 := by decide +kernel

private theorem box19941_22_gram261_run : box19941_22_gram260_left.bind (run row19941Orientation.signs 70 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4a0b380b360526532a0b150b140b1b671b031b7306320b0736052653270b150b16320b073605270b150b165716120b073a043605250b1708187b381b3b073b731) = box19941_22_gram261_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4a0b380b360526532a0b150b140b1b671b031b7306320b0736052653270b150b16320b073605270b150b165716120b073a043605250b1708187b381b3b073b731 box19941_22_gram261_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4 box19941_22_gram261_run32_eq (box19941_22_gram261_run64_eq))

def box19941_22_gram261 : Tree 12 := .close 70 0x906490626052653290819231903164b063b0b6a0b640b63063203210b6a760b4938491842153b6526052653243b1b671b25184b064b081b0b4a02150b730a6306320612053104310a0b460b4a0b380b360526532a0b150b140b1b671b031b7306320b0736052653270b150b16320b073605270b150b165716120b073a043605250b1708187b381b3b073b731
private theorem box19941_22_gram261_checked : box19941_22_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram260_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram261_run (by decide +kernel)

private def box19941_22_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram260_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram262_run0 : Option (Grid 12) := box19941_22_gram262_run0Rows.map Grid.ofRows
private theorem box19941_22_gram262_run0_eq : (box19941_22_gram260_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram262_run0 := by decide +kernel

private theorem box19941_22_gram262_run : box19941_22_gram260_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram262_run0 :=
  box19941_22_gram262_run0_eq

def box19941_22_gram262 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram262_checked : box19941_22_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram260_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram262_run (by decide +kernel)

def box19941_22_gram260 : Tree 12 := .split 15 0xb07370b4b7a3a341b0414031743070b443517430a1b4b65254b1b251b051 3 11 (-105357406632723) box19941_22_gram261 box19941_22_gram262
private theorem box19941_22_gram260_checked : box19941_22_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram260_run box19941_22_gram260_left_eq box19941_22_gram260_right_eq box19941_22_gram261_checked box19941_22_gram262_checked

private def box19941_22_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram259_right.bind (run row19941Orientation.signs 26 0x70b4743070b46320b7a3a04360526532a341b0415041743140316571435163206120a2b5a5b4a1b4605254b150b1b251b051b041))).map Grid.toRows)
private def box19941_22_gram263_run0 : Option (Grid 12) := box19941_22_gram263_run0Rows.map Grid.ofRows
private theorem box19941_22_gram263_run0_eq : (box19941_22_gram259_right.bind (run row19941Orientation.signs 26 0x70b4743070b46320b7a3a04360526532a341b0415041743140316571435163206120a2b5a5b4a1b4605254b150b1b251b051b041)) = box19941_22_gram263_run0 := by decide +kernel

private theorem box19941_22_gram263_run : box19941_22_gram259_right.bind (run row19941Orientation.signs 26 0x70b4743070b46320b7a3a04360526532a341b0415041743140316571435163206120a2b5a5b4a1b4605254b150b1b251b051b041) = box19941_22_gram263_run0 :=
  box19941_22_gram263_run0_eq

private def box19941_22_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram263_run0 0 0 3 11 (-105357406632723) false).map Grid.toRows)
private def box19941_22_gram263_left : Option (Grid 12) := box19941_22_gram263_leftRows.map Grid.ofRows
private theorem box19941_22_gram263_left_eq : splitChild? row19941Orientation.signs box19941_22_gram263_run0 0 0 3 11 (-105357406632723) false = box19941_22_gram263_left := by decide +kernel

private def box19941_22_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram263_run0 0 0 3 11 (-105357406632723) true).map Grid.toRows)
private def box19941_22_gram263_right : Option (Grid 12) := box19941_22_gram263_rightRows.map Grid.ofRows
private theorem box19941_22_gram263_right_eq : splitChild? row19941Orientation.signs box19941_22_gram263_run0 0 0 3 11 (-105357406632723) true = box19941_22_gram263_right := by decide +kernel

private def box19941_22_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram263_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a63063203210b6a7a1b5a5b380a3b07321536052a5b150b17081b671a05153414031a63043baa0b4a8b387b3a1b381b3a0b3b7a3b073))).map Grid.toRows)
private def box19941_22_gram264_run0 : Option (Grid 12) := box19941_22_gram264_run0Rows.map Grid.ofRows
private theorem box19941_22_gram264_run0_eq : (box19941_22_gram263_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a63063203210b6a7a1b5a5b380a3b07321536052a5b150b17081b671a05153414031a63043baa0b4a8b387b3a1b381b3a0b3b7a3b073)) = box19941_22_gram264_run0 := by decide +kernel

private def box19941_22_gram264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram264_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3))).map Grid.toRows)
private def box19941_22_gram264_run32 : Option (Grid 12) := box19941_22_gram264_run32Rows.map Grid.ofRows
private theorem box19941_22_gram264_run32_eq : (box19941_22_gram264_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3)) = box19941_22_gram264_run32 := by decide +kernel

private def box19941_22_gram264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram264_run32.bind (run row19941Orientation.signs 8 0xb2a3a263a653b2535362653263b032a0))).map Grid.toRows)
private def box19941_22_gram264_run64 : Option (Grid 12) := box19941_22_gram264_run64Rows.map Grid.ofRows
private theorem box19941_22_gram264_run64_eq : (box19941_22_gram264_run32.bind (run row19941Orientation.signs 8 0xb2a3a263a653b2535362653263b032a0)) = box19941_22_gram264_run64 := by decide +kernel

private theorem box19941_22_gram264_run : box19941_22_gram263_left.bind (run row19941Orientation.signs 72 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a63063203210b6a7a1b5a5b380a3b07321536052a5b150b17081b671a05153414031a63043baa0b4a8b387b3a1b381b3a0b3b7a3b073) = box19941_22_gram264_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a63063203210b6a7a1b5a5b380a3b07321536052a5b150b17081b671a05153414031a63043baa0b4a8b387b3a1b381b3a0b3b7a3b073 box19941_22_gram264_run0_eq (run_from_eq row19941Orientation.signs 32 8 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3 box19941_22_gram264_run32_eq (box19941_22_gram264_run64_eq))

def box19941_22_gram264 : Tree 12 := .close 72 0xb2a3a263a653b2535362653263b032a0a0b3a263a063b05163b0b6806370a630a0b370b380a3a2535062b051a05160b45062b68060b4869464b0b680b6a7869484b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a63063203210b6a7a1b5a5b380a3b07321536052a5b150b17081b671a05153414031a63043baa0b4a8b387b3a1b381b3a0b3b7a3b073
private theorem box19941_22_gram264_checked : box19941_22_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram263_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram264_run (by decide +kernel)

private def box19941_22_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram263_right.bind (run row19941Orientation.signs 9 0xb15454b3b45353625431321021b5b25343b1))).map Grid.toRows)
private def box19941_22_gram265_run0 : Option (Grid 12) := box19941_22_gram265_run0Rows.map Grid.ofRows
private theorem box19941_22_gram265_run0_eq : (box19941_22_gram263_right.bind (run row19941Orientation.signs 9 0xb15454b3b45353625431321021b5b25343b1)) = box19941_22_gram265_run0 := by decide +kernel

private theorem box19941_22_gram265_run : box19941_22_gram263_right.bind (run row19941Orientation.signs 9 0xb15454b3b45353625431321021b5b25343b1) = box19941_22_gram265_run0 :=
  box19941_22_gram265_run0_eq

def box19941_22_gram265 : Tree 12 := .close 9 0xb15454b3b45353625431321021b5b25343b1
private theorem box19941_22_gram265_checked : box19941_22_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram263_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram265_run (by decide +kernel)

def box19941_22_gram263 : Tree 12 := .split 26 0x70b4743070b46320b7a3a04360526532a341b0415041743140316571435163206120a2b5a5b4a1b4605254b150b1b251b051b041 3 11 (-105357406632723) box19941_22_gram264 box19941_22_gram265
private theorem box19941_22_gram263_checked : box19941_22_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram259_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram263_run box19941_22_gram263_left_eq box19941_22_gram263_right_eq box19941_22_gram264_checked box19941_22_gram265_checked

def box19941_22_gram259 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (82539853424829) box19941_22_gram260 box19941_22_gram263
private theorem box19941_22_gram259_checked : box19941_22_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram258_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram259_run box19941_22_gram259_left_eq box19941_22_gram259_right_eq box19941_22_gram260_checked box19941_22_gram263_checked

private theorem box19941_22_gram266_run : box19941_22_gram258_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram258_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram258_right

private def box19941_22_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram258_right 0 0 1 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram266_left : Option (Grid 12) := box19941_22_gram266_leftRows.map Grid.ofRows
private theorem box19941_22_gram266_left_eq : splitChild? row19941Orientation.signs box19941_22_gram258_right 0 0 1 11 (82539853424829) false = box19941_22_gram266_left := by decide +kernel

private def box19941_22_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram258_right 0 0 1 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram266_right : Option (Grid 12) := box19941_22_gram266_rightRows.map Grid.ofRows
private theorem box19941_22_gram266_right_eq : splitChild? row19941Orientation.signs box19941_22_gram258_right 0 0 1 11 (82539853424829) true = box19941_22_gram266_right := by decide +kernel

private def box19941_22_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram266_left.bind (run row19941Orientation.signs 4 0x435154b1b051b731))).map Grid.toRows)
private def box19941_22_gram267_run0 : Option (Grid 12) := box19941_22_gram267_run0Rows.map Grid.ofRows
private theorem box19941_22_gram267_run0_eq : (box19941_22_gram266_left.bind (run row19941Orientation.signs 4 0x435154b1b051b731)) = box19941_22_gram267_run0 := by decide +kernel

private theorem box19941_22_gram267_run : box19941_22_gram266_left.bind (run row19941Orientation.signs 4 0x435154b1b051b731) = box19941_22_gram267_run0 :=
  box19941_22_gram267_run0_eq

private def box19941_22_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram267_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram267_left : Option (Grid 12) := box19941_22_gram267_leftRows.map Grid.ofRows
private theorem box19941_22_gram267_left_eq : splitChild? row19941Orientation.signs box19941_22_gram267_run0 0 0 4 11 (59722300216936) false = box19941_22_gram267_left := by decide +kernel

private def box19941_22_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram267_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram267_right : Option (Grid 12) := box19941_22_gram267_rightRows.map Grid.ofRows
private theorem box19941_22_gram267_right_eq : splitChild? row19941Orientation.signs box19941_22_gram267_run0 0 0 4 11 (59722300216936) true = box19941_22_gram267_right := by decide +kernel

private def box19941_22_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram267_left.bind (run row19941Orientation.signs 32 0xa65361526532a05163206052653250b1b0737051632075ba71ba40b1b730605270b1b754b07370b150b1657174306120b754b073605250b17051b341a3414031743075bab754b07374534351705175ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram268_run0 : Option (Grid 12) := box19941_22_gram268_run0Rows.map Grid.ofRows
private theorem box19941_22_gram268_run0_eq : (box19941_22_gram267_left.bind (run row19941Orientation.signs 32 0xa65361526532a05163206052653250b1b0737051632075ba71ba40b1b730605270b1b754b07370b150b1657174306120b754b073605250b17051b341a3414031743075bab754b07374534351705175ba43baa5b4a1b454b1)) = box19941_22_gram268_run0 := by decide +kernel

private def box19941_22_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram268_run0.bind (run row19941Orientation.signs 12 0xa65361526532a05163206052653250b1b0737051632075ba))).map Grid.toRows)
private def box19941_22_gram268_run32 : Option (Grid 12) := box19941_22_gram268_run32Rows.map Grid.ofRows
private theorem box19941_22_gram268_run32_eq : (box19941_22_gram268_run0.bind (run row19941Orientation.signs 12 0xa65361526532a05163206052653250b1b0737051632075ba)) = box19941_22_gram268_run32 := by decide +kernel

private theorem box19941_22_gram268_run : box19941_22_gram267_left.bind (run row19941Orientation.signs 44 0xa65361526532a05163206052653250b1b0737051632075ba71ba40b1b730605270b1b754b07370b150b1657174306120b754b073605250b17051b341a3414031743075bab754b07374534351705175ba43baa5b4a1b454b1) = box19941_22_gram268_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xa65361526532a05163206052653250b1b0737051632075ba71ba40b1b730605270b1b754b07370b150b1657174306120b754b073605250b17051b341a3414031743075bab754b07374534351705175ba43baa5b4a1b454b1 box19941_22_gram268_run0_eq (box19941_22_gram268_run32_eq)

private def box19941_22_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram268_run32 0 0 3 11 (-108346707435087) false).map Grid.toRows)
private def box19941_22_gram268_left : Option (Grid 12) := box19941_22_gram268_leftRows.map Grid.ofRows
private theorem box19941_22_gram268_left_eq : splitChild? row19941Orientation.signs box19941_22_gram268_run32 0 0 3 11 (-108346707435087) false = box19941_22_gram268_left := by decide +kernel

private def box19941_22_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram268_run32 0 0 3 11 (-108346707435087) true).map Grid.toRows)
private def box19941_22_gram268_right : Option (Grid 12) := box19941_22_gram268_rightRows.map Grid.ofRows
private theorem box19941_22_gram268_right_eq : splitChild? row19941Orientation.signs box19941_22_gram268_run32 0 0 3 11 (-108346707435087) true = box19941_22_gram268_right := by decide +kernel

private def box19941_22_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram268_left.bind (run row19941Orientation.signs 30 0x60b4b064b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869480b3605250b140b1b671b03184b064b0b730b6a7b073b671b730))).map Grid.toRows)
private def box19941_22_gram269_run0 : Option (Grid 12) := box19941_22_gram269_run0Rows.map Grid.ofRows
private theorem box19941_22_gram269_run0_eq : (box19941_22_gram268_left.bind (run row19941Orientation.signs 30 0x60b4b064b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869480b3605250b140b1b671b03184b064b0b730b6a7b073b671b730)) = box19941_22_gram269_run0 := by decide +kernel

private theorem box19941_22_gram269_run : box19941_22_gram268_left.bind (run row19941Orientation.signs 30 0x60b4b064b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869480b3605250b140b1b671b03184b064b0b730b6a7b073b671b730) = box19941_22_gram269_run0 :=
  box19941_22_gram269_run0_eq

def box19941_22_gram269 : Tree 12 := .close 30 0x60b4b064b65460526532b671635164b061b0b6a0b680b730a6306320a0b460b4869480b3605250b140b1b671b03184b064b0b730b6a7b073b671b730
private theorem box19941_22_gram269_checked : box19941_22_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram268_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram269_run (by decide +kernel)

private def box19941_22_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram268_right.bind (run row19941Orientation.signs 4 0xb54353b143b143b0))).map Grid.toRows)
private def box19941_22_gram270_run0 : Option (Grid 12) := box19941_22_gram270_run0Rows.map Grid.ofRows
private theorem box19941_22_gram270_run0_eq : (box19941_22_gram268_right.bind (run row19941Orientation.signs 4 0xb54353b143b143b0)) = box19941_22_gram270_run0 := by decide +kernel

private theorem box19941_22_gram270_run : box19941_22_gram268_right.bind (run row19941Orientation.signs 4 0xb54353b143b143b0) = box19941_22_gram270_run0 :=
  box19941_22_gram270_run0_eq

def box19941_22_gram270 : Tree 12 := .close 4 0xb54353b143b143b0
private theorem box19941_22_gram270_checked : box19941_22_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram268_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram270_run (by decide +kernel)

def box19941_22_gram268 : Tree 12 := .split 44 0xa65361526532a05163206052653250b1b0737051632075ba71ba40b1b730605270b1b754b07370b150b1657174306120b754b073605250b17051b341a3414031743075bab754b07374534351705175ba43baa5b4a1b454b1 3 11 (-108346707435087) box19941_22_gram269 box19941_22_gram270
private theorem box19941_22_gram268_checked : box19941_22_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram267_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram268_run box19941_22_gram268_left_eq box19941_22_gram268_right_eq box19941_22_gram269_checked box19941_22_gram270_checked

private def box19941_22_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram267_right.bind (run row19941Orientation.signs 32 0x74ba71bab7546052653250b17031632075ba74ba71ba6175b754b073b341703174ba71bab754605250b1657174ba43ba71bab754b073705175ba74baa5b4a3b4a1b474b154b1))).map Grid.toRows)
private def box19941_22_gram271_run0 : Option (Grid 12) := box19941_22_gram271_run0Rows.map Grid.ofRows
private theorem box19941_22_gram271_run0_eq : (box19941_22_gram267_right.bind (run row19941Orientation.signs 32 0x74ba71bab7546052653250b17031632075ba74ba71ba6175b754b073b341703174ba71bab754605250b1657174ba43ba71bab754b073705175ba74baa5b4a3b4a1b474b154b1)) = box19941_22_gram271_run0 := by decide +kernel

private def box19941_22_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram271_run0.bind (run row19941Orientation.signs 3 0x74ba71bab754))).map Grid.toRows)
private def box19941_22_gram271_run32 : Option (Grid 12) := box19941_22_gram271_run32Rows.map Grid.ofRows
private theorem box19941_22_gram271_run32_eq : (box19941_22_gram271_run0.bind (run row19941Orientation.signs 3 0x74ba71bab754)) = box19941_22_gram271_run32 := by decide +kernel

private theorem box19941_22_gram271_run : box19941_22_gram267_right.bind (run row19941Orientation.signs 35 0x74ba71bab7546052653250b17031632075ba74ba71ba6175b754b073b341703174ba71bab754605250b1657174ba43ba71bab754b073705175ba74baa5b4a3b4a1b474b154b1) = box19941_22_gram271_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x74ba71bab7546052653250b17031632075ba74ba71ba6175b754b073b341703174ba71bab754605250b1657174ba43ba71bab754b073705175ba74baa5b4a3b4a1b474b154b1 box19941_22_gram271_run0_eq (box19941_22_gram271_run32_eq)

private def box19941_22_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram271_run32 0 0 3 11 (-106428438214713) false).map Grid.toRows)
private def box19941_22_gram271_left : Option (Grid 12) := box19941_22_gram271_leftRows.map Grid.ofRows
private theorem box19941_22_gram271_left_eq : splitChild? row19941Orientation.signs box19941_22_gram271_run32 0 0 3 11 (-106428438214713) false = box19941_22_gram271_left := by decide +kernel

private def box19941_22_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram271_run32 0 0 3 11 (-106428438214713) true).map Grid.toRows)
private def box19941_22_gram271_right : Option (Grid 12) := box19941_22_gram271_rightRows.map Grid.ofRows
private theorem box19941_22_gram271_right_eq : splitChild? row19941Orientation.signs box19941_22_gram271_run32 0 0 3 11 (-106428438214713) true = box19941_22_gram271_right := by decide +kernel

private def box19941_22_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram271_left.bind (run row19941Orientation.signs 32 0xb064b65460526532b6a1b67164b061b06370b730a630b6a761b460b4a6536052653264b150b140b1b671b03170316370b73071bab6a7a3b4b754b073a653615265324371a05170316370))).map Grid.toRows)
private def box19941_22_gram272_run0 : Option (Grid 12) := box19941_22_gram272_run0Rows.map Grid.ofRows
private theorem box19941_22_gram272_run0_eq : (box19941_22_gram271_left.bind (run row19941Orientation.signs 32 0xb064b65460526532b6a1b67164b061b06370b730a630b6a761b460b4a6536052653264b150b140b1b671b03170316370b73071bab6a7a3b4b754b073a653615265324371a05170316370)) = box19941_22_gram272_run0 := by decide +kernel

private def box19941_22_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram272_run0.bind (run row19941Orientation.signs 5 0xb064b65460526532b6a1))).map Grid.toRows)
private def box19941_22_gram272_run32 : Option (Grid 12) := box19941_22_gram272_run32Rows.map Grid.ofRows
private theorem box19941_22_gram272_run32_eq : (box19941_22_gram272_run0.bind (run row19941Orientation.signs 5 0xb064b65460526532b6a1)) = box19941_22_gram272_run32 := by decide +kernel

private theorem box19941_22_gram272_run : box19941_22_gram271_left.bind (run row19941Orientation.signs 37 0xb064b65460526532b6a1b67164b061b06370b730a630b6a761b460b4a6536052653264b150b140b1b671b03170316370b73071bab6a7a3b4b754b073a653615265324371a05170316370) = box19941_22_gram272_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb064b65460526532b6a1b67164b061b06370b730a630b6a761b460b4a6536052653264b150b140b1b671b03170316370b73071bab6a7a3b4b754b073a653615265324371a05170316370 box19941_22_gram272_run0_eq (box19941_22_gram272_run32_eq)

def box19941_22_gram272 : Tree 12 := .close 37 0xb064b65460526532b6a1b67164b061b06370b730a630b6a761b460b4a6536052653264b150b140b1b671b03170316370b73071bab6a7a3b4b754b073a653615265324371a05170316370
private theorem box19941_22_gram272_checked : box19941_22_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram271_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram272_run (by decide +kernel)

private def box19941_22_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram271_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram273_run0 : Option (Grid 12) := box19941_22_gram273_run0Rows.map Grid.ofRows
private theorem box19941_22_gram273_run0_eq : (box19941_22_gram271_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram273_run0 := by decide +kernel

private theorem box19941_22_gram273_run : box19941_22_gram271_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram273_run0 :=
  box19941_22_gram273_run0_eq

def box19941_22_gram273 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram273_checked : box19941_22_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram273_run (by decide +kernel)

def box19941_22_gram271 : Tree 12 := .split 35 0x74ba71bab7546052653250b17031632075ba74ba71ba6175b754b073b341703174ba71bab754605250b1657174ba43ba71bab754b073705175ba74baa5b4a3b4a1b474b154b1 3 11 (-106428438214713) box19941_22_gram272 box19941_22_gram273
private theorem box19941_22_gram271_checked : box19941_22_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram267_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram271_run box19941_22_gram271_left_eq box19941_22_gram271_right_eq box19941_22_gram272_checked box19941_22_gram273_checked

def box19941_22_gram267 : Tree 12 := .split 4 0x435154b1b051b731 4 11 (59722300216936) box19941_22_gram268 box19941_22_gram271
private theorem box19941_22_gram267_checked : box19941_22_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram266_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram267_run box19941_22_gram267_left_eq box19941_22_gram267_right_eq box19941_22_gram268_checked box19941_22_gram271_checked

private def box19941_22_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram266_right.bind (run row19941Orientation.signs 5 0x435154b1b251b051b731))).map Grid.toRows)
private def box19941_22_gram274_run0 : Option (Grid 12) := box19941_22_gram274_run0Rows.map Grid.ofRows
private theorem box19941_22_gram274_run0_eq : (box19941_22_gram266_right.bind (run row19941Orientation.signs 5 0x435154b1b251b051b731)) = box19941_22_gram274_run0 := by decide +kernel

private theorem box19941_22_gram274_run : box19941_22_gram266_right.bind (run row19941Orientation.signs 5 0x435154b1b251b051b731) = box19941_22_gram274_run0 :=
  box19941_22_gram274_run0_eq

private def box19941_22_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram274_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram274_left : Option (Grid 12) := box19941_22_gram274_leftRows.map Grid.ofRows
private theorem box19941_22_gram274_left_eq : splitChild? row19941Orientation.signs box19941_22_gram274_run0 0 0 4 11 (59722300216936) false = box19941_22_gram274_left := by decide +kernel

private def box19941_22_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram274_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram274_right : Option (Grid 12) := box19941_22_gram274_rightRows.map Grid.ofRows
private theorem box19941_22_gram274_right_eq : splitChild? row19941Orientation.signs box19941_22_gram274_run0 0 0 4 11 (59722300216936) true = box19941_22_gram274_right := by decide +kernel

private def box19941_22_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram274_left.bind (run row19941Orientation.signs 16 0x6571a051a341612075bab754605243515041403175ba74ba43baa5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram275_run0 : Option (Grid 12) := box19941_22_gram275_run0Rows.map Grid.ofRows
private theorem box19941_22_gram275_run0_eq : (box19941_22_gram274_left.bind (run row19941Orientation.signs 16 0x6571a051a341612075bab754605243515041403175ba74ba43baa5b4a1b454b1)) = box19941_22_gram275_run0 := by decide +kernel

private theorem box19941_22_gram275_run : box19941_22_gram274_left.bind (run row19941Orientation.signs 16 0x6571a051a341612075bab754605243515041403175ba74ba43baa5b4a1b454b1) = box19941_22_gram275_run0 :=
  box19941_22_gram275_run0_eq

private def box19941_22_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram275_run0 0 0 3 11 (-105357406632723) false).map Grid.toRows)
private def box19941_22_gram275_left : Option (Grid 12) := box19941_22_gram275_leftRows.map Grid.ofRows
private theorem box19941_22_gram275_left_eq : splitChild? row19941Orientation.signs box19941_22_gram275_run0 0 0 3 11 (-105357406632723) false = box19941_22_gram275_left := by decide +kernel

private def box19941_22_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram275_run0 0 0 3 11 (-105357406632723) true).map Grid.toRows)
private def box19941_22_gram275_right : Option (Grid 12) := box19941_22_gram275_rightRows.map Grid.ofRows
private theorem box19941_22_gram275_right_eq : splitChild? row19941Orientation.signs box19941_22_gram275_run0 0 0 3 11 (-105357406632723) true = box19941_22_gram275_right := by decide +kernel

private def box19941_22_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram275_left.bind (run row19941Orientation.signs 28 0xb6a7a63060b46320b6a76052653250b1b67184b0a63063206120b07380736052653250b14031632043ba71ba87b381b370b3b0737051b731))).map Grid.toRows)
private def box19941_22_gram276_run0 : Option (Grid 12) := box19941_22_gram276_run0Rows.map Grid.ofRows
private theorem box19941_22_gram276_run0_eq : (box19941_22_gram275_left.bind (run row19941Orientation.signs 28 0xb6a7a63060b46320b6a76052653250b1b67184b0a63063206120b07380736052653250b14031632043ba71ba87b381b370b3b0737051b731)) = box19941_22_gram276_run0 := by decide +kernel

private theorem box19941_22_gram276_run : box19941_22_gram275_left.bind (run row19941Orientation.signs 28 0xb6a7a63060b46320b6a76052653250b1b67184b0a63063206120b07380736052653250b14031632043ba71ba87b381b370b3b0737051b731) = box19941_22_gram276_run0 :=
  box19941_22_gram276_run0_eq

private def box19941_22_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram276_run0 0 0 1 11 (88244241726802) false).map Grid.toRows)
private def box19941_22_gram276_left : Option (Grid 12) := box19941_22_gram276_leftRows.map Grid.ofRows
private theorem box19941_22_gram276_left_eq : splitChild? row19941Orientation.signs box19941_22_gram276_run0 0 0 1 11 (88244241726802) false = box19941_22_gram276_left := by decide +kernel

private def box19941_22_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram276_run0 0 0 1 11 (88244241726802) true).map Grid.toRows)
private def box19941_22_gram276_right : Option (Grid 12) := box19941_22_gram276_rightRows.map Grid.ofRows
private theorem box19941_22_gram276_right_eq : splitChild? row19941Orientation.signs box19941_22_gram276_run0 0 0 1 11 (88244241726802) true = box19941_22_gram276_right := by decide +kernel

private def box19941_22_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram276_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184b654817360526532a3419041403164b0b68071bab6a76375869491846532435184b064b0b680a630632075bab6a7a5b4a1b48694605254b150b1b051b73164b0))).map Grid.toRows)
private def box19941_22_gram277_run0 : Option (Grid 12) := box19941_22_gram277_run0Rows.map Grid.ofRows
private theorem box19941_22_gram277_run0_eq : (box19941_22_gram276_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184b654817360526532a3419041403164b0b68071bab6a76375869491846532435184b064b0b680a630632075bab6a7a5b4a1b48694605254b150b1b051b73164b0)) = box19941_22_gram277_run0 := by decide +kernel

private def box19941_22_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram277_run0.bind (run row19941Orientation.signs 29 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184))).map Grid.toRows)
private def box19941_22_gram277_run32 : Option (Grid 12) := box19941_22_gram277_run32Rows.map Grid.ofRows
private theorem box19941_22_gram277_run32_eq : (box19941_22_gram277_run0.bind (run row19941Orientation.signs 29 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184)) = box19941_22_gram277_run32 := by decide +kernel

private theorem box19941_22_gram277_run : box19941_22_gram276_left.bind (run row19941Orientation.signs 61 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184b654817360526532a3419041403164b0b68071bab6a76375869491846532435184b064b0b680a630632075bab6a7a5b4a1b48694605254b150b1b051b73164b0) = box19941_22_gram277_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184b654817360526532a3419041403164b0b68071bab6a76375869491846532435184b064b0b680a630632075bab6a7a5b4a1b48694605254b150b1b051b73164b0 box19941_22_gram277_run0_eq (box19941_22_gram277_run32_eq)

def box19941_22_gram277 : Tree 12 := .close 61 0x809480b3b063906240b1b6a1927197617261b05161302130321097a6a97621b5b265a964b653a65350626052653264b063b0b63061b460b49184b654817360526532a3419041403164b0b68071bab6a76375869491846532435184b064b0b680a630632075bab6a7a5b4a1b48694605254b150b1b051b73164b0
private theorem box19941_22_gram277_checked : box19941_22_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram276_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram277_run (by decide +kernel)

private def box19941_22_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram276_right.bind (run row19941Orientation.signs 32 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b460b49184b654a8b3817380737253215365329781b6714351a341534184b064b06320612071bab6a7a1b460b4918487b381b3605254b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_22_gram278_run0 : Option (Grid 12) := box19941_22_gram278_run0Rows.map Grid.ofRows
private theorem box19941_22_gram278_run0_eq : (box19941_22_gram276_right.bind (run row19941Orientation.signs 32 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b460b49184b654a8b3817380737253215365329781b6714351a341534184b064b06320612071bab6a7a1b460b4918487b381b3605254b150b140b1b671b051b731)) = box19941_22_gram278_run0 := by decide +kernel

private def box19941_22_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram278_run0.bind (run row19941Orientation.signs 21 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b4))).map Grid.toRows)
private def box19941_22_gram278_run32 : Option (Grid 12) := box19941_22_gram278_run32Rows.map Grid.ofRows
private theorem box19941_22_gram278_run32_eq : (box19941_22_gram278_run0.bind (run row19941Orientation.signs 21 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b4)) = box19941_22_gram278_run32 := by decide +kernel

private theorem box19941_22_gram278_run : box19941_22_gram276_right.bind (run row19941Orientation.signs 53 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b460b49184b654a8b3817380737253215365329781b6714351a341534184b064b06320612071bab6a7a1b460b4918487b381b3605254b150b140b1b671b051b731) = box19941_22_gram278_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b460b49184b654a8b3817380737253215365329781b6714351a341534184b064b06320612071bab6a7a1b460b4918487b381b3605254b150b140b1b671b051b731 box19941_22_gram278_run0_eq (box19941_22_gram278_run32_eq)

def box19941_22_gram278 : Tree 12 := .close 53 0x4098809480a3a063a653906260526532927197617261a3419041403184b063b061b0b6302130321061b460b49184b654a8b3817380737253215365329781b6714351a341534184b064b06320612071bab6a7a1b460b4918487b381b3605254b150b140b1b671b051b731
private theorem box19941_22_gram278_checked : box19941_22_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram276_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram278_run (by decide +kernel)

def box19941_22_gram276 : Tree 12 := .split 28 0xb6a7a63060b46320b6a76052653250b1b67184b0a63063206120b07380736052653250b14031632043ba71ba87b381b370b3b0737051b731 1 11 (88244241726802) box19941_22_gram277 box19941_22_gram278
private theorem box19941_22_gram276_checked : box19941_22_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram275_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram276_run box19941_22_gram276_left_eq box19941_22_gram276_right_eq box19941_22_gram277_checked box19941_22_gram278_checked

private def box19941_22_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram275_right.bind (run row19941Orientation.signs 8 0x54b35362653243b1321043ba21b5b253))).map Grid.toRows)
private def box19941_22_gram279_run0 : Option (Grid 12) := box19941_22_gram279_run0Rows.map Grid.ofRows
private theorem box19941_22_gram279_run0_eq : (box19941_22_gram275_right.bind (run row19941Orientation.signs 8 0x54b35362653243b1321043ba21b5b253)) = box19941_22_gram279_run0 := by decide +kernel

private theorem box19941_22_gram279_run : box19941_22_gram275_right.bind (run row19941Orientation.signs 8 0x54b35362653243b1321043ba21b5b253) = box19941_22_gram279_run0 :=
  box19941_22_gram279_run0_eq

def box19941_22_gram279 : Tree 12 := .close 8 0x54b35362653243b1321043ba21b5b253
private theorem box19941_22_gram279_checked : box19941_22_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram275_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram279_run (by decide +kernel)

def box19941_22_gram275 : Tree 12 := .split 16 0x6571a051a341612075bab754605243515041403175ba74ba43baa5b4a1b454b1 3 11 (-105357406632723) box19941_22_gram276 box19941_22_gram279
private theorem box19941_22_gram275_checked : box19941_22_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram275_run box19941_22_gram275_left_eq box19941_22_gram275_right_eq box19941_22_gram276_checked box19941_22_gram279_checked

private def box19941_22_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram274_right.bind (run row19941Orientation.signs 18 0xa6536532632074ba605250b171bab754b07365717051a34175ba74ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_22_gram280_run0 : Option (Grid 12) := box19941_22_gram280_run0Rows.map Grid.ofRows
private theorem box19941_22_gram280_run0_eq : (box19941_22_gram274_right.bind (run row19941Orientation.signs 18 0xa6536532632074ba605250b171bab754b07365717051a34175ba74ba71baa5b4a1b454b1)) = box19941_22_gram280_run0 := by decide +kernel

private theorem box19941_22_gram280_run : box19941_22_gram274_right.bind (run row19941Orientation.signs 18 0xa6536532632074ba605250b171bab754b07365717051a34175ba74ba71baa5b4a1b454b1) = box19941_22_gram280_run0 :=
  box19941_22_gram280_run0_eq

private def box19941_22_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram280_run0 0 0 3 11 (-105357406632723) false).map Grid.toRows)
private def box19941_22_gram280_left : Option (Grid 12) := box19941_22_gram280_leftRows.map Grid.ofRows
private theorem box19941_22_gram280_left_eq : splitChild? row19941Orientation.signs box19941_22_gram280_run0 0 0 3 11 (-105357406632723) false = box19941_22_gram280_left := by decide +kernel

private def box19941_22_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram280_run0 0 0 3 11 (-105357406632723) true).map Grid.toRows)
private def box19941_22_gram280_right : Option (Grid 12) := box19941_22_gram280_rightRows.map Grid.ofRows
private theorem box19941_22_gram280_right_eq : splitChild? row19941Orientation.signs box19941_22_gram280_run0 0 0 3 11 (-105357406632723) true = box19941_22_gram280_right := by decide +kernel

private def box19941_22_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram280_left.bind (run row19941Orientation.signs 6 0x65326320605250b1b6a7b073))).map Grid.toRows)
private def box19941_22_gram281_run0 : Option (Grid 12) := box19941_22_gram281_run0Rows.map Grid.ofRows
private theorem box19941_22_gram281_run0_eq : (box19941_22_gram280_left.bind (run row19941Orientation.signs 6 0x65326320605250b1b6a7b073)) = box19941_22_gram281_run0 := by decide +kernel

private theorem box19941_22_gram281_run : box19941_22_gram280_left.bind (run row19941Orientation.signs 6 0x65326320605250b1b6a7b073) = box19941_22_gram281_run0 :=
  box19941_22_gram281_run0_eq

private def box19941_22_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram281_run0 0 0 1 11 (88244241726802) false).map Grid.toRows)
private def box19941_22_gram281_left : Option (Grid 12) := box19941_22_gram281_leftRows.map Grid.ofRows
private theorem box19941_22_gram281_left_eq : splitChild? row19941Orientation.signs box19941_22_gram281_run0 0 0 1 11 (88244241726802) false = box19941_22_gram281_left := by decide +kernel

private def box19941_22_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram281_run0 0 0 1 11 (88244241726802) true).map Grid.toRows)
private def box19941_22_gram281_right : Option (Grid 12) := box19941_22_gram281_rightRows.map Grid.ofRows
private theorem box19941_22_gram281_right_eq : splitChild? row19941Orientation.signs box19941_22_gram281_run0 0 0 1 11 (88244241726802) true = box19941_22_gram281_right := by decide +kernel

private def box19941_22_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram281_left.bind (run row19941Orientation.signs 32 0x631061ba61b460b4b65461526052653264b063b0b630b6a7a675637560b4b754a6536052653274ba6375b7546532a5b175b1b671612074ba71ba6375a1b475b154b150b140b1b051b731))).map Grid.toRows)
private def box19941_22_gram282_run0 : Option (Grid 12) := box19941_22_gram282_run0Rows.map Grid.ofRows
private theorem box19941_22_gram282_run0_eq : (box19941_22_gram281_left.bind (run row19941Orientation.signs 32 0x631061ba61b460b4b65461526052653264b063b0b630b6a7a675637560b4b754a6536052653274ba6375b7546532a5b175b1b671612074ba71ba6375a1b475b154b150b140b1b051b731)) = box19941_22_gram282_run0 := by decide +kernel

private def box19941_22_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram282_run0.bind (run row19941Orientation.signs 5 0x631061ba61b460b4b654))).map Grid.toRows)
private def box19941_22_gram282_run32 : Option (Grid 12) := box19941_22_gram282_run32Rows.map Grid.ofRows
private theorem box19941_22_gram282_run32_eq : (box19941_22_gram282_run0.bind (run row19941Orientation.signs 5 0x631061ba61b460b4b654)) = box19941_22_gram282_run32 := by decide +kernel

private theorem box19941_22_gram282_run : box19941_22_gram281_left.bind (run row19941Orientation.signs 37 0x631061ba61b460b4b65461526052653264b063b0b630b6a7a675637560b4b754a6536052653274ba6375b7546532a5b175b1b671612074ba71ba6375a1b475b154b150b140b1b051b731) = box19941_22_gram282_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x631061ba61b460b4b65461526052653264b063b0b630b6a7a675637560b4b754a6536052653274ba6375b7546532a5b175b1b671612074ba71ba6375a1b475b154b150b140b1b051b731 box19941_22_gram282_run0_eq (box19941_22_gram282_run32_eq)

def box19941_22_gram282 : Tree 12 := .close 37 0x631061ba61b460b4b65461526052653264b063b0b630b6a7a675637560b4b754a6536052653274ba6375b7546532a5b175b1b671612074ba71ba6375a1b475b154b150b140b1b051b731
private theorem box19941_22_gram282_checked : box19941_22_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram281_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram282_run (by decide +kernel)

private def box19941_22_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram281_right.bind (run row19941Orientation.signs 32 0xb1a661a5a16561b4b654a654a563a6536152653264b1b6a1a34163b061b0b630b6a761b460b4b654a6536052653264b1b671435161206375a5b4a1b461b460b4605275b164b154b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_22_gram283_run0 : Option (Grid 12) := box19941_22_gram283_run0Rows.map Grid.ofRows
private theorem box19941_22_gram283_run0_eq : (box19941_22_gram281_right.bind (run row19941Orientation.signs 32 0xb1a661a5a16561b4b654a654a563a6536152653264b1b6a1a34163b061b0b630b6a761b460b4b654a6536052653264b1b671435161206375a5b4a1b461b460b4605275b164b154b150b140b1b671b051b731)) = box19941_22_gram283_run0 := by decide +kernel

private def box19941_22_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram283_run0.bind (run row19941Orientation.signs 9 0xb1a661a5a16561b4b654a654a563a6536152))).map Grid.toRows)
private def box19941_22_gram283_run32 : Option (Grid 12) := box19941_22_gram283_run32Rows.map Grid.ofRows
private theorem box19941_22_gram283_run32_eq : (box19941_22_gram283_run0.bind (run row19941Orientation.signs 9 0xb1a661a5a16561b4b654a654a563a6536152)) = box19941_22_gram283_run32 := by decide +kernel

private theorem box19941_22_gram283_run : box19941_22_gram281_right.bind (run row19941Orientation.signs 41 0xb1a661a5a16561b4b654a654a563a6536152653264b1b6a1a34163b061b0b630b6a761b460b4b654a6536052653264b1b671435161206375a5b4a1b461b460b4605275b164b154b150b140b1b671b051b731) = box19941_22_gram283_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb1a661a5a16561b4b654a654a563a6536152653264b1b6a1a34163b061b0b630b6a761b460b4b654a6536052653264b1b671435161206375a5b4a1b461b460b4605275b164b154b150b140b1b671b051b731 box19941_22_gram283_run0_eq (box19941_22_gram283_run32_eq)

def box19941_22_gram283 : Tree 12 := .close 41 0xb1a661a5a16561b4b654a654a563a6536152653264b1b6a1a34163b061b0b630b6a761b460b4b654a6536052653264b1b671435161206375a5b4a1b461b460b4605275b164b154b150b140b1b671b051b731
private theorem box19941_22_gram283_checked : box19941_22_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram283_run (by decide +kernel)

def box19941_22_gram281 : Tree 12 := .split 6 0x65326320605250b1b6a7b073 1 11 (88244241726802) box19941_22_gram282 box19941_22_gram283
private theorem box19941_22_gram281_checked : box19941_22_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram280_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram281_run box19941_22_gram281_left_eq box19941_22_gram281_right_eq box19941_22_gram282_checked box19941_22_gram283_checked

private def box19941_22_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram280_right.bind (run row19941Orientation.signs 32 0xb63232b1b6a1b251b34163b0213061203210b6a743b521b561b460b4a653b25353626052b63264b150b140b1b671b251b730213063206120321043bab6a721b5b754b073b253))).map Grid.toRows)
private def box19941_22_gram284_run0 : Option (Grid 12) := box19941_22_gram284_run0Rows.map Grid.ofRows
private theorem box19941_22_gram284_run0_eq : (box19941_22_gram280_right.bind (run row19941Orientation.signs 32 0xb63232b1b6a1b251b34163b0213061203210b6a743b521b561b460b4a653b25353626052b63264b150b140b1b671b251b730213063206120321043bab6a721b5b754b073b253)) = box19941_22_gram284_run0 := by decide +kernel

private def box19941_22_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram284_run0.bind (run row19941Orientation.signs 3 0xb63232b1b6a1))).map Grid.toRows)
private def box19941_22_gram284_run32 : Option (Grid 12) := box19941_22_gram284_run32Rows.map Grid.ofRows
private theorem box19941_22_gram284_run32_eq : (box19941_22_gram284_run0.bind (run row19941Orientation.signs 3 0xb63232b1b6a1)) = box19941_22_gram284_run32 := by decide +kernel

private theorem box19941_22_gram284_run : box19941_22_gram280_right.bind (run row19941Orientation.signs 35 0xb63232b1b6a1b251b34163b0213061203210b6a743b521b561b460b4a653b25353626052b63264b150b140b1b671b251b730213063206120321043bab6a721b5b754b073b253) = box19941_22_gram284_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb63232b1b6a1b251b34163b0213061203210b6a743b521b561b460b4a653b25353626052b63264b150b140b1b671b251b730213063206120321043bab6a721b5b754b073b253 box19941_22_gram284_run0_eq (box19941_22_gram284_run32_eq)

def box19941_22_gram284 : Tree 12 := .close 35 0xb63232b1b6a1b251b34163b0213061203210b6a743b521b561b460b4a653b25353626052b63264b150b140b1b671b251b730213063206120321043bab6a721b5b754b073b253
private theorem box19941_22_gram284_checked : box19941_22_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram280_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram284_run (by decide +kernel)

def box19941_22_gram280 : Tree 12 := .split 18 0xa6536532632074ba605250b171bab754b07365717051a34175ba74ba71baa5b4a1b454b1 3 11 (-105357406632723) box19941_22_gram281 box19941_22_gram284
private theorem box19941_22_gram280_checked : box19941_22_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram274_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram280_run box19941_22_gram280_left_eq box19941_22_gram280_right_eq box19941_22_gram281_checked box19941_22_gram284_checked

def box19941_22_gram274 : Tree 12 := .split 5 0x435154b1b251b051b731 4 11 (59722300216936) box19941_22_gram275 box19941_22_gram280
private theorem box19941_22_gram274_checked : box19941_22_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram266_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram274_run box19941_22_gram274_left_eq box19941_22_gram274_right_eq box19941_22_gram275_checked box19941_22_gram280_checked

def box19941_22_gram266 : Tree 12 := .split 0 0x0 1 11 (82539853424829) box19941_22_gram267 box19941_22_gram274
private theorem box19941_22_gram266_checked : box19941_22_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram258_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram266_run box19941_22_gram266_left_eq box19941_22_gram266_right_eq box19941_22_gram267_checked box19941_22_gram274_checked

def box19941_22_gram258 : Tree 12 := .split 0 0x0 4 11 (48313523612990) box19941_22_gram259 box19941_22_gram266
private theorem box19941_22_gram258_checked : box19941_22_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram257_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram258_run box19941_22_gram258_left_eq box19941_22_gram258_right_eq box19941_22_gram259_checked box19941_22_gram266_checked

private def box19941_22_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram257_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031))).map Grid.toRows)
private def box19941_22_gram285_run0 : Option (Grid 12) := box19941_22_gram285_run0Rows.map Grid.ofRows
private theorem box19941_22_gram285_run0_eq : (box19941_22_gram257_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031)) = box19941_22_gram285_run0 := by decide +kernel

private theorem box19941_22_gram285_run : box19941_22_gram257_right.bind (run row19941Orientation.signs 10 0x21b0b1302130321021b5b083b25353b1b231b031) = box19941_22_gram285_run0 :=
  box19941_22_gram285_run0_eq

def box19941_22_gram285 : Tree 12 := .close 10 0x21b0b1302130321021b5b083b25353b1b231b031
private theorem box19941_22_gram285_checked : box19941_22_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram257_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram285_run (by decide +kernel)

def box19941_22_gram257 : Tree 12 := .split 2 0xb251b051 3 11 (-93948630028777) box19941_22_gram258 box19941_22_gram285
theorem box19941_22_gram257_checked : box19941_22_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram256_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram257_run box19941_22_gram257_left_eq box19941_22_gram257_right_eq box19941_22_gram258_checked box19941_22_gram285_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
