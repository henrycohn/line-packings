module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_23_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram274_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_23_gram275_run0 : Option (Grid 12) := box19941_23_gram275_run0Rows.map Grid.ofRows
private theorem box19941_23_gram275_run0_eq : (box19941_23_gram274_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_23_gram275_run0 := by decide +kernel

private theorem box19941_23_gram275_run : box19941_23_gram274_left.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_23_gram275_run0 :=
  box19941_23_gram275_run0_eq

private def box19941_23_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram275_run0 0 0 1 11 (82972851789725) false).map Grid.toRows)
private def box19941_23_gram275_left : Option (Grid 12) := box19941_23_gram275_leftRows.map Grid.ofRows
private theorem box19941_23_gram275_left_eq : splitChild? row19941Orientation.signs box19941_23_gram275_run0 0 0 1 11 (82972851789725) false = box19941_23_gram275_left := by decide +kernel

private def box19941_23_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram275_run0 0 0 1 11 (82972851789725) true).map Grid.toRows)
private def box19941_23_gram275_right : Option (Grid 12) := box19941_23_gram275_rightRows.map Grid.ofRows
private theorem box19941_23_gram275_right_eq : splitChild? row19941Orientation.signs box19941_23_gram275_run0 0 0 1 11 (82972851789725) true = box19941_23_gram275_right := by decide +kernel

private def box19941_23_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram275_left.bind (run row19941Orientation.signs 13 0xb07370b4743070b4b7a3a341b041403174304351a1b454b1b051))).map Grid.toRows)
private def box19941_23_gram276_run0 : Option (Grid 12) := box19941_23_gram276_run0Rows.map Grid.ofRows
private theorem box19941_23_gram276_run0_eq : (box19941_23_gram275_left.bind (run row19941Orientation.signs 13 0xb07370b4743070b4b7a3a341b041403174304351a1b454b1b051)) = box19941_23_gram276_run0 := by decide +kernel

private theorem box19941_23_gram276_run : box19941_23_gram275_left.bind (run row19941Orientation.signs 13 0xb07370b4743070b4b7a3a341b041403174304351a1b454b1b051) = box19941_23_gram276_run0 :=
  box19941_23_gram276_run0_eq

private def box19941_23_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram276_run0 0 0 3 11 (-105745263104633) false).map Grid.toRows)
private def box19941_23_gram276_left : Option (Grid 12) := box19941_23_gram276_leftRows.map Grid.ofRows
private theorem box19941_23_gram276_left_eq : splitChild? row19941Orientation.signs box19941_23_gram276_run0 0 0 3 11 (-105745263104633) false = box19941_23_gram276_left := by decide +kernel

private def box19941_23_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram276_run0 0 0 3 11 (-105745263104633) true).map Grid.toRows)
private def box19941_23_gram276_right : Option (Grid 12) := box19941_23_gram276_rightRows.map Grid.ofRows
private theorem box19941_23_gram276_right_eq : splitChild? row19941Orientation.signs box19941_23_gram276_run0 0 0 3 11 (-105745263104633) true = box19941_23_gram276_right := by decide +kernel

private def box19941_23_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram276_left.bind (run row19941Orientation.signs 21 0x6052653250b1b7306320b073605270b1b07370b150b165716120b073605250b1708187b381b3b073b731))).map Grid.toRows)
private def box19941_23_gram277_run0 : Option (Grid 12) := box19941_23_gram277_run0Rows.map Grid.ofRows
private theorem box19941_23_gram277_run0_eq : (box19941_23_gram276_left.bind (run row19941Orientation.signs 21 0x6052653250b1b7306320b073605270b1b07370b150b165716120b073605250b1708187b381b3b073b731)) = box19941_23_gram277_run0 := by decide +kernel

private theorem box19941_23_gram277_run : box19941_23_gram276_left.bind (run row19941Orientation.signs 21 0x6052653250b1b7306320b073605270b1b07370b150b165716120b073605250b1708187b381b3b073b731) = box19941_23_gram277_run0 :=
  box19941_23_gram277_run0_eq

private def box19941_23_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram277_run0 0 0 4 11 (37428029159914) false).map Grid.toRows)
private def box19941_23_gram277_left : Option (Grid 12) := box19941_23_gram277_leftRows.map Grid.ofRows
private theorem box19941_23_gram277_left_eq : splitChild? row19941Orientation.signs box19941_23_gram277_run0 0 0 4 11 (37428029159914) false = box19941_23_gram277_left := by decide +kernel

private def box19941_23_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram277_run0 0 0 4 11 (37428029159914) true).map Grid.toRows)
private def box19941_23_gram277_right : Option (Grid 12) := box19941_23_gram277_rightRows.map Grid.ofRows
private theorem box19941_23_gram277_right_eq : splitChild? row19941Orientation.signs box19941_23_gram277_run0 0 0 4 11 (37428029159914) true = box19941_23_gram277_right := by decide +kernel

private def box19941_23_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram277_left.bind (run row19941Orientation.signs 32 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a6306320321075ba54ba43bab6a7a3b4a0b49184a5b3a0b380b370b3b7a32153605250b1a6714351a3415341b031403184b074ba43baa5b4a1b4b043a043653254b143b16320))).map Grid.toRows)
private def box19941_23_gram278_run0 : Option (Grid 12) := box19941_23_gram278_run0Rows.map Grid.ofRows
private theorem box19941_23_gram278_run0_eq : (box19941_23_gram277_left.bind (run row19941Orientation.signs 32 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a6306320321075ba54ba43bab6a7a3b4a0b49184a5b3a0b380b370b3b7a32153605250b1a6714351a3415341b031403184b074ba43baa5b4a1b4b043a043653254b143b16320)) = box19941_23_gram278_run0 := by decide +kernel

private def box19941_23_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram278_run0.bind (run row19941Orientation.signs 18 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a63063203210))).map Grid.toRows)
private def box19941_23_gram278_run32 : Option (Grid 12) := box19941_23_gram278_run32Rows.map Grid.ofRows
private theorem box19941_23_gram278_run32_eq : (box19941_23_gram278_run0.bind (run row19941Orientation.signs 18 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a63063203210)) = box19941_23_gram278_run32 := by decide +kernel

private theorem box19941_23_gram278_run : box19941_23_gram277_left.bind (run row19941Orientation.signs 50 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a6306320321075ba54ba43bab6a7a3b4a0b49184a5b3a0b380b370b3b7a32153605250b1a6714351a3415341b031403184b074ba43baa5b4a1b4b043a043653254b143b16320) = box19941_23_gram278_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a6306320321075ba54ba43bab6a7a3b4a0b49184a5b3a0b380b370b3b7a32153605250b1a6714351a3415341b031403184b074ba43baa5b4a1b4b043a043653254b143b16320 box19941_23_gram278_run0_eq (box19941_23_gram278_run32_eq)

def box19941_23_gram278 : Tree 12 := .close 50 0x84b084909076976480a3745360526532a341534190414031a8b064b0b6a0a6306320321075ba54ba43bab6a7a3b4a0b49184a5b3a0b380b370b3b7a32153605250b1a6714351a3415341b031403184b074ba43baa5b4a1b4b043a043653254b143b16320
private theorem box19941_23_gram278_checked : box19941_23_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram277_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram278_run (by decide +kernel)

private def box19941_23_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram277_right.bind (run row19941Orientation.signs 32 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a65321536052653250b140b1a3415341b03184b064b063203210b6a7a5b3a0b380b3a6532153b04343b1b6714351a051a3415341403143baa5b4a1b46152653254b16320))).map Grid.toRows)
private def box19941_23_gram279_run0 : Option (Grid 12) := box19941_23_gram279_run0Rows.map Grid.ofRows
private theorem box19941_23_gram279_run0_eq : (box19941_23_gram277_right.bind (run row19941Orientation.signs 32 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a65321536052653250b140b1a3415341b03184b064b063203210b6a7a5b3a0b380b3a6532153b04343b1b6714351a051a3415341403143baa5b4a1b46152653254b16320)) = box19941_23_gram279_run0 := by decide +kernel

private def box19941_23_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram279_run0.bind (run row19941Orientation.signs 23 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a6532153))).map Grid.toRows)
private def box19941_23_gram279_run32 : Option (Grid 12) := box19941_23_gram279_run32Rows.map Grid.ofRows
private theorem box19941_23_gram279_run32_eq : (box19941_23_gram279_run0.bind (run row19941Orientation.signs 23 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a6532153)) = box19941_23_gram279_run32 := by decide +kernel

private theorem box19941_23_gram279_run : box19941_23_gram277_right.bind (run row19941Orientation.signs 55 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a65321536052653250b140b1a3415341b03184b064b063203210b6a7a5b3a0b380b3a6532153b04343b1b6714351a051a3415341403143baa5b4a1b46152653254b16320) = box19941_23_gram279_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a65321536052653250b140b1a3415341b03184b064b063203210b6a7a5b3a0b380b3a6532153b04343b1b6714351a051a3415341403143baa5b4a1b46152653254b16320 box19941_23_gram279_run0_eq (box19941_23_gram279_run32_eq)

def box19941_23_gram279 : Tree 12 := .close 55 0xb45154606540652060b4b65460526532635164b061b0b6a0b680a63063203210b6a7a0b460b4869480b3a65321536052653250b140b1a3415341b03184b064b063203210b6a7a5b3a0b380b3a6532153b04343b1b6714351a051a3415341403143baa5b4a1b46152653254b16320
private theorem box19941_23_gram279_checked : box19941_23_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram277_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram279_run (by decide +kernel)

def box19941_23_gram277 : Tree 12 := .split 21 0x6052653250b1b7306320b073605270b1b07370b150b165716120b073605250b1708187b381b3b073b731 4 11 (37428029159914) box19941_23_gram278 box19941_23_gram279
private theorem box19941_23_gram277_checked : box19941_23_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram276_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram277_run box19941_23_gram277_left_eq box19941_23_gram277_right_eq box19941_23_gram278_checked box19941_23_gram279_checked

private def box19941_23_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram276_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_23_gram280_run0 : Option (Grid 12) := box19941_23_gram280_run0Rows.map Grid.ofRows
private theorem box19941_23_gram280_run0_eq : (box19941_23_gram276_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_23_gram280_run0 := by decide +kernel

private theorem box19941_23_gram280_run : box19941_23_gram276_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_23_gram280_run0 :=
  box19941_23_gram280_run0_eq

def box19941_23_gram280 : Tree 12 := .close 1 0xb031
private theorem box19941_23_gram280_checked : box19941_23_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram276_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram280_run (by decide +kernel)

def box19941_23_gram276 : Tree 12 := .split 13 0xb07370b4743070b4b7a3a341b041403174304351a1b454b1b051 3 11 (-105745263104633) box19941_23_gram277 box19941_23_gram280
private theorem box19941_23_gram276_checked : box19941_23_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram275_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram276_run box19941_23_gram276_left_eq box19941_23_gram276_right_eq box19941_23_gram277_checked box19941_23_gram280_checked

private def box19941_23_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram275_right.bind (run row19941Orientation.signs 26 0x61526532632070b4a04360525041403143bab7a374a3a341653265714351a05163206120a2b5a5b4a1b4605254b150b1b051b041))).map Grid.toRows)
private def box19941_23_gram281_run0 : Option (Grid 12) := box19941_23_gram281_run0Rows.map Grid.ofRows
private theorem box19941_23_gram281_run0_eq : (box19941_23_gram275_right.bind (run row19941Orientation.signs 26 0x61526532632070b4a04360525041403143bab7a374a3a341653265714351a05163206120a2b5a5b4a1b4605254b150b1b051b041)) = box19941_23_gram281_run0 := by decide +kernel

private theorem box19941_23_gram281_run : box19941_23_gram275_right.bind (run row19941Orientation.signs 26 0x61526532632070b4a04360525041403143bab7a374a3a341653265714351a05163206120a2b5a5b4a1b4605254b150b1b051b041) = box19941_23_gram281_run0 :=
  box19941_23_gram281_run0_eq

private def box19941_23_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram281_run0 0 0 3 11 (-105745263104633) false).map Grid.toRows)
private def box19941_23_gram281_left : Option (Grid 12) := box19941_23_gram281_leftRows.map Grid.ofRows
private theorem box19941_23_gram281_left_eq : splitChild? row19941Orientation.signs box19941_23_gram281_run0 0 0 3 11 (-105745263104633) false = box19941_23_gram281_left := by decide +kernel

private def box19941_23_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram281_run0 0 0 3 11 (-105745263104633) true).map Grid.toRows)
private def box19941_23_gram281_right : Option (Grid 12) := box19941_23_gram281_rightRows.map Grid.ofRows
private theorem box19941_23_gram281_right_eq : splitChild? row19941Orientation.signs box19941_23_gram281_run0 0 0 3 11 (-105745263104633) true = box19941_23_gram281_right := by decide +kernel

private def box19941_23_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram281_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7a1b560b4a5b380a3b07321536052a5b17081b671a05153415041403164b0a63043bab6a7a8b387b3a1b381b3a0b3b7a3b0736032b671a671b731213063203210))).map Grid.toRows)
private def box19941_23_gram282_run0 : Option (Grid 12) := box19941_23_gram282_run0Rows.map Grid.ofRows
private theorem box19941_23_gram282_run0_eq : (box19941_23_gram281_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7a1b560b4a5b380a3b07321536052a5b17081b671a05153415041403164b0a63043bab6a7a8b387b3a1b381b3a0b3b7a3b0736032b671a671b731213063203210)) = box19941_23_gram282_run0 := by decide +kernel

private def box19941_23_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram282_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7))).map Grid.toRows)
private def box19941_23_gram282_run32 : Option (Grid 12) := box19941_23_gram282_run32Rows.map Grid.ofRows
private theorem box19941_23_gram282_run32_eq : (box19941_23_gram282_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7)) = box19941_23_gram282_run32 := by decide +kernel

private def box19941_23_gram282_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram282_run32.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b4))).map Grid.toRows)
private def box19941_23_gram282_run64 : Option (Grid 12) := box19941_23_gram282_run64Rows.map Grid.ofRows
private theorem box19941_23_gram282_run64_eq : (box19941_23_gram282_run32.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b4)) = box19941_23_gram282_run64 := by decide +kernel

private def box19941_23_gram282_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram282_run64.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694))).map Grid.toRows)
private def box19941_23_gram282_run96 : Option (Grid 12) := box19941_23_gram282_run96Rows.map Grid.ofRows
private theorem box19941_23_gram282_run96_eq : (box19941_23_gram282_run64.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694)) = box19941_23_gram282_run96 := by decide +kernel

private def box19941_23_gram282_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram282_run96.bind (run row19941Orientation.signs 5 0xb2a3a263a653b2535362))).map Grid.toRows)
private def box19941_23_gram282_run128 : Option (Grid 12) := box19941_23_gram282_run128Rows.map Grid.ofRows
private theorem box19941_23_gram282_run128_eq : (box19941_23_gram282_run96.bind (run row19941Orientation.signs 5 0xb2a3a263a653b2535362)) = box19941_23_gram282_run128 := by decide +kernel

private theorem box19941_23_gram282_run : box19941_23_gram281_left.bind (run row19941Orientation.signs 133 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7a1b560b4a5b380a3b07321536052a5b17081b671a05153415041403164b0a63043bab6a7a8b387b3a1b381b3a0b3b7a3b0736032b671a671b731213063203210) = box19941_23_gram282_run128 :=
  run_from_eq row19941Orientation.signs 32 101 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7a1b560b4a5b380a3b07321536052a5b17081b671a05153415041403164b0a63043bab6a7a8b387b3a1b381b3a0b3b7a3b0736032b671a671b731213063203210 box19941_23_gram282_run0_eq (run_from_eq row19941Orientation.signs 32 69 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7 box19941_23_gram282_run32_eq (run_from_eq row19941Orientation.signs 32 37 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b4 box19941_23_gram282_run64_eq (run_from_eq row19941Orientation.signs 32 5 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694 box19941_23_gram282_run96_eq (box19941_23_gram282_run128_eq))))

def box19941_23_gram282 : Tree 12 := .close 133 0xb2a3a263a653b2535362653263b032a0a0b3b6a3b0a3a263a063a653a2536052653250b1b05163b0b6303210b6a7b0a321535062605250b1b051a051b6806370b730a130213060b48694a0b370b3b0a35062b051a05164b0b680a13060b48694a0b380a35062b051a05184b064b0b680321060b4869480a321535062b051a05164b0b6802130321060b486942153506264b0b6802130321060b4869464b0b680b6a78694215384b064b0b680a630b6a760b4869480a3605250b1a05184b064b0a630213063203210b6a7a1b560b4a5b380a3b07321536052a5b17081b671a05153415041403164b0a63043bab6a7a8b387b3a1b381b3a0b3b7a3b0736032b671a671b731213063203210
private theorem box19941_23_gram282_checked : box19941_23_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram281_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram282_run (by decide +kernel)

private def box19941_23_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram281_right.bind (run row19941Orientation.signs 21 0x31a5a365a5b4a5b354b3536265326320321021b5a653b2536052534150415431403154baa5b343b1b251))).map Grid.toRows)
private def box19941_23_gram283_run0 : Option (Grid 12) := box19941_23_gram283_run0Rows.map Grid.ofRows
private theorem box19941_23_gram283_run0_eq : (box19941_23_gram281_right.bind (run row19941Orientation.signs 21 0x31a5a365a5b4a5b354b3536265326320321021b5a653b2536052534150415431403154baa5b343b1b251)) = box19941_23_gram283_run0 := by decide +kernel

private theorem box19941_23_gram283_run : box19941_23_gram281_right.bind (run row19941Orientation.signs 21 0x31a5a365a5b4a5b354b3536265326320321021b5a653b2536052534150415431403154baa5b343b1b251) = box19941_23_gram283_run0 :=
  box19941_23_gram283_run0_eq

def box19941_23_gram283 : Tree 12 := .close 21 0x31a5a365a5b4a5b354b3536265326320321021b5a653b2536052534150415431403154baa5b343b1b251
private theorem box19941_23_gram283_checked : box19941_23_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram281_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram283_run (by decide +kernel)

def box19941_23_gram281 : Tree 12 := .split 26 0x61526532632070b4a04360525041403143bab7a374a3a341653265714351a05163206120a2b5a5b4a1b4605254b150b1b051b041 3 11 (-105745263104633) box19941_23_gram282 box19941_23_gram283
private theorem box19941_23_gram281_checked : box19941_23_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram275_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram281_run box19941_23_gram281_left_eq box19941_23_gram281_right_eq box19941_23_gram282_checked box19941_23_gram283_checked

def box19941_23_gram275 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (82972851789725) box19941_23_gram276 box19941_23_gram281
theorem box19941_23_gram275_checked : box19941_23_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram274_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram275_run box19941_23_gram275_left_eq box19941_23_gram275_right_eq box19941_23_gram276_checked box19941_23_gram281_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
