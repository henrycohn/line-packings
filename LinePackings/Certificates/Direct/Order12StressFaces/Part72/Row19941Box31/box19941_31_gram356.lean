module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram348_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3))).map Grid.toRows)
private def box19941_31_gram356_run0 : Option (Grid 12) := box19941_31_gram356_run0Rows.map Grid.ofRows
private theorem box19941_31_gram356_run0_eq : (box19941_31_gram348_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3)) = box19941_31_gram356_run0 := by decide +kernel

private theorem box19941_31_gram356_run : box19941_31_gram348_right.bind (run row19941Orientation.signs 9 0x65716120605250b16571b073708187b381b3) = box19941_31_gram356_run0 :=
  box19941_31_gram356_run0_eq

private def box19941_31_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram356_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
private def box19941_31_gram356_left : Option (Grid 12) := box19941_31_gram356_leftRows.map Grid.ofRows
private theorem box19941_31_gram356_left_eq : splitChild? row19941Orientation.signs box19941_31_gram356_run0 0 0 4 11 (64039745413261) false = box19941_31_gram356_left := by decide +kernel

private def box19941_31_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram356_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
private def box19941_31_gram356_right : Option (Grid 12) := box19941_31_gram356_rightRows.map Grid.ofRows
private theorem box19941_31_gram356_right_eq : splitChild? row19941Orientation.signs box19941_31_gram356_run0 0 0 4 11 (64039745413261) true = box19941_31_gram356_right := by decide +kernel

private def box19941_31_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram356_left.bind (run row19941Orientation.signs 16 0x215321303210b0a32153a3412130321021534351a051534143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram357_run0 : Option (Grid 12) := box19941_31_gram357_run0Rows.map Grid.ofRows
private theorem box19941_31_gram357_run0_eq : (box19941_31_gram356_left.bind (run row19941Orientation.signs 16 0x215321303210b0a32153a3412130321021534351a051534143baa5b4a1b454b1)) = box19941_31_gram357_run0 := by decide +kernel

private theorem box19941_31_gram357_run : box19941_31_gram356_left.bind (run row19941Orientation.signs 16 0x215321303210b0a32153a3412130321021534351a051534143baa5b4a1b454b1) = box19941_31_gram357_run0 :=
  box19941_31_gram357_run0_eq

private def box19941_31_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram357_run0 0 0 1 11 (92051113150987) false).map Grid.toRows)
private def box19941_31_gram357_left : Option (Grid 12) := box19941_31_gram357_leftRows.map Grid.ofRows
private theorem box19941_31_gram357_left_eq : splitChild? row19941Orientation.signs box19941_31_gram357_run0 0 0 1 11 (92051113150987) false = box19941_31_gram357_left := by decide +kernel

private def box19941_31_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram357_run0 0 0 1 11 (92051113150987) true).map Grid.toRows)
private def box19941_31_gram357_right : Option (Grid 12) := box19941_31_gram357_rightRows.map Grid.ofRows
private theorem box19941_31_gram357_right_eq : splitChild? row19941Orientation.signs box19941_31_gram357_run0 0 0 1 11 (92051113150987) true = box19941_31_gram357_right := by decide +kernel

private def box19941_31_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram357_left.bind (run row19941Orientation.signs 32 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a630213063203210b6a7215360526532603250b1a3414031b730a630213063203210b0a321536052653260324351a051a3415341213063203210a5b4a1b4a0b354b150b1b051))).map Grid.toRows)
private def box19941_31_gram358_run0 : Option (Grid 12) := box19941_31_gram358_run0Rows.map Grid.ofRows
private theorem box19941_31_gram358_run0_eq : (box19941_31_gram357_left.bind (run row19941Orientation.signs 32 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a630213063203210b6a7215360526532603250b1a3414031b730a630213063203210b0a321536052653260324351a051a3415341213063203210a5b4a1b4a0b354b150b1b051)) = box19941_31_gram358_run0 := by decide +kernel

private def box19941_31_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram358_run0.bind (run row19941Orientation.signs 23 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a63021306320))).map Grid.toRows)
private def box19941_31_gram358_run32 : Option (Grid 12) := box19941_31_gram358_run32Rows.map Grid.ofRows
private theorem box19941_31_gram358_run32_eq : (box19941_31_gram358_run0.bind (run row19941Orientation.signs 23 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a63021306320)) = box19941_31_gram358_run32 := by decide +kernel

private theorem box19941_31_gram358_run : box19941_31_gram357_left.bind (run row19941Orientation.signs 55 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a630213063203210b6a7215360526532603250b1a3414031b730a630213063203210b0a321536052653260324351a051a3415341213063203210a5b4a1b4a0b354b150b1b051) = box19941_31_gram358_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a630213063203210b6a7215360526532603250b1a3414031b730a630213063203210b0a321536052653260324351a051a3415341213063203210a5b4a1b4a0b354b150b1b051 box19941_31_gram358_run0_eq (box19941_31_gram358_run32_eq)

private def box19941_31_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram358_run32 0 0 3 11 (-103255660246080) false).map Grid.toRows)
private def box19941_31_gram358_left : Option (Grid 12) := box19941_31_gram358_leftRows.map Grid.ofRows
private theorem box19941_31_gram358_left_eq : splitChild? row19941Orientation.signs box19941_31_gram358_run32 0 0 3 11 (-103255660246080) false = box19941_31_gram358_left := by decide +kernel

private def box19941_31_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram358_run32 0 0 3 11 (-103255660246080) true).map Grid.toRows)
private def box19941_31_gram358_right : Option (Grid 12) := box19941_31_gram358_rightRows.map Grid.ofRows
private theorem box19941_31_gram358_right_eq : splitChild? row19941Orientation.signs box19941_31_gram358_run32 0 0 3 11 (-103255660246080) true = box19941_31_gram358_right := by decide +kernel

private def box19941_31_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram358_left.bind (run row19941Orientation.signs 32 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265b6a3b6536052653263b0b63063203210b6a760b421536052653250b15341403164b0a63021306320321043bab6a760b4a8b3a0b3b0a32153b731a63063203210))).map Grid.toRows)
private def box19941_31_gram359_run0 : Option (Grid 12) := box19941_31_gram359_run0Rows.map Grid.ofRows
private theorem box19941_31_gram359_run0_eq : (box19941_31_gram358_left.bind (run row19941Orientation.signs 32 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265b6a3b6536052653263b0b63063203210b6a760b421536052653250b15341403164b0a63021306320321043bab6a760b4a8b3a0b3b0a32153b731a63063203210)) = box19941_31_gram359_run0 := by decide +kernel

private def box19941_31_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram359_run0.bind (run row19941Orientation.signs 24 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265))).map Grid.toRows)
private def box19941_31_gram359_run32 : Option (Grid 12) := box19941_31_gram359_run32Rows.map Grid.ofRows
private theorem box19941_31_gram359_run32_eq : (box19941_31_gram359_run0.bind (run row19941Orientation.signs 24 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265)) = box19941_31_gram359_run32 := by decide +kernel

private theorem box19941_31_gram359_run : box19941_31_gram358_left.bind (run row19941Orientation.signs 56 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265b6a3b6536052653263b0b63063203210b6a760b421536052653250b15341403164b0a63021306320321043bab6a760b4a8b3a0b3b0a32153b731a63063203210) = box19941_31_gram359_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265b6a3b6536052653263b0b63063203210b6a760b421536052653250b15341403164b0a63021306320321043bab6a760b4a8b3a0b3b0a32153b731a63063203210 box19941_31_gram359_run0_eq (box19941_31_gram359_run32_eq)

def box19941_31_gram359 : Tree 12 := .close 56 0x4296928682b542b564a5b2a5a6b386b3a5b385b3b6a385a3b2a3a563a263b653a653a2535362653263b0321021b5b265b6a3b6536052653263b0b63063203210b6a760b421536052653250b15341403164b0a63021306320321043bab6a760b4a8b3a0b3b0a32153b731a63063203210
private theorem box19941_31_gram359_checked : box19941_31_gram359.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram358_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram359_run (by decide +kernel)

private def box19941_31_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram358_right.bind (run row19941Orientation.signs 10 0x65406530643063205310605243b150b140b1b031))).map Grid.toRows)
private def box19941_31_gram360_run0 : Option (Grid 12) := box19941_31_gram360_run0Rows.map Grid.ofRows
private theorem box19941_31_gram360_run0_eq : (box19941_31_gram358_right.bind (run row19941Orientation.signs 10 0x65406530643063205310605243b150b140b1b031)) = box19941_31_gram360_run0 := by decide +kernel

private theorem box19941_31_gram360_run : box19941_31_gram358_right.bind (run row19941Orientation.signs 10 0x65406530643063205310605243b150b140b1b031) = box19941_31_gram360_run0 :=
  box19941_31_gram360_run0_eq

def box19941_31_gram360 : Tree 12 := .close 10 0x65406530643063205310605243b150b140b1b031
private theorem box19941_31_gram360_checked : box19941_31_gram360.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram358_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram360_run (by decide +kernel)

def box19941_31_gram358 : Tree 12 := .split 55 0xb6a760b4a630213063203210b6a760b421536052653250b1b730a63063203210b6a760b4b0a32153a630213063203210b6a7215360526532603250b1a3414031b730a630213063203210b0a321536052653260324351a051a3415341213063203210a5b4a1b4a0b354b150b1b051 3 11 (-103255660246080) box19941_31_gram359 box19941_31_gram360
private theorem box19941_31_gram358_checked : box19941_31_gram358.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram357_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram358_run box19941_31_gram358_left_eq box19941_31_gram358_right_eq box19941_31_gram359_checked box19941_31_gram360_checked

private def box19941_31_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram357_right.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b25353626052b63265324351b251b0515031213063203210b6a721b5b25353625341a63021306320321021b5a1b4b25360526532603254b150b1b251b731213063203210))).map Grid.toRows)
private def box19941_31_gram361_run0 : Option (Grid 12) := box19941_31_gram361_run0Rows.map Grid.ofRows
private theorem box19941_31_gram361_run0_eq : (box19941_31_gram357_right.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b25353626052b63265324351b251b0515031213063203210b6a721b5b25353625341a63021306320321021b5a1b4b25360526532603254b150b1b251b731213063203210)) = box19941_31_gram361_run0 := by decide +kernel

private def box19941_31_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram361_run0.bind (run row19941Orientation.signs 15 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b2535362))).map Grid.toRows)
private def box19941_31_gram361_run32 : Option (Grid 12) := box19941_31_gram361_run32Rows.map Grid.ofRows
private theorem box19941_31_gram361_run32_eq : (box19941_31_gram361_run0.bind (run row19941Orientation.signs 15 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b2535362)) = box19941_31_gram361_run32 := by decide +kernel

private theorem box19941_31_gram361_run : box19941_31_gram357_right.bind (run row19941Orientation.signs 47 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b25353626052b63265324351b251b0515031213063203210b6a721b5b25353625341a63021306320321021b5a1b4b25360526532603254b150b1b251b731213063203210) = box19941_31_gram361_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b25353626052b63265324351b251b0515031213063203210b6a721b5b25353625341a63021306320321021b5a1b4b25360526532603254b150b1b251b731213063203210 box19941_31_gram361_run0_eq (box19941_31_gram361_run32_eq)

def box19941_31_gram361 : Tree 12 := .close 47 0xb2a3a263a653b253a25353626532a34163b06320321021b5a5b3b25353626052b63265324351b251b0515031213063203210b6a721b5b25353625341a63021306320321021b5a1b4b25360526532603254b150b1b251b731213063203210
private theorem box19941_31_gram361_checked : box19941_31_gram361.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram357_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram361_run (by decide +kernel)

def box19941_31_gram357 : Tree 12 := .split 16 0x215321303210b0a32153a3412130321021534351a051534143baa5b4a1b454b1 1 11 (92051113150987) box19941_31_gram358 box19941_31_gram361
private theorem box19941_31_gram357_checked : box19941_31_gram357.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram356_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram357_run box19941_31_gram357_left_eq box19941_31_gram357_right_eq box19941_31_gram358_checked box19941_31_gram361_checked

private def box19941_31_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram356_right.bind (run row19941Orientation.signs 9 0x6052b07343515341703143ba71baa1b454b1))).map Grid.toRows)
private def box19941_31_gram362_run0 : Option (Grid 12) := box19941_31_gram362_run0Rows.map Grid.ofRows
private theorem box19941_31_gram362_run0_eq : (box19941_31_gram356_right.bind (run row19941Orientation.signs 9 0x6052b07343515341703143ba71baa1b454b1)) = box19941_31_gram362_run0 := by decide +kernel

private theorem box19941_31_gram362_run : box19941_31_gram356_right.bind (run row19941Orientation.signs 9 0x6052b07343515341703143ba71baa1b454b1) = box19941_31_gram362_run0 :=
  box19941_31_gram362_run0_eq

private def box19941_31_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram362_run0 0 0 1 11 (92051113150987) false).map Grid.toRows)
private def box19941_31_gram362_left : Option (Grid 12) := box19941_31_gram362_leftRows.map Grid.ofRows
private theorem box19941_31_gram362_left_eq : splitChild? row19941Orientation.signs box19941_31_gram362_run0 0 0 1 11 (92051113150987) false = box19941_31_gram362_left := by decide +kernel

private def box19941_31_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram362_run0 0 0 1 11 (92051113150987) true).map Grid.toRows)
private def box19941_31_gram362_right : Option (Grid 12) := box19941_31_gram362_rightRows.map Grid.ofRows
private theorem box19941_31_gram362_right_eq : splitChild? row19941Orientation.signs box19941_31_gram362_run0 0 0 1 11 (92051113150987) true = box19941_31_gram362_right := by decide +kernel

private def box19941_31_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram362_left.bind (run row19941Orientation.signs 26 0x21303210b6a76175a6532153615265324351a341534121306320321075ba71baa5b4a1b421536052653254b150b1b051b7316320))).map Grid.toRows)
private def box19941_31_gram363_run0 : Option (Grid 12) := box19941_31_gram363_run0Rows.map Grid.ofRows
private theorem box19941_31_gram363_run0_eq : (box19941_31_gram362_left.bind (run row19941Orientation.signs 26 0x21303210b6a76175a6532153615265324351a341534121306320321075ba71baa5b4a1b421536052653254b150b1b051b7316320)) = box19941_31_gram363_run0 := by decide +kernel

private theorem box19941_31_gram363_run : box19941_31_gram362_left.bind (run row19941Orientation.signs 26 0x21303210b6a76175a6532153615265324351a341534121306320321075ba71baa5b4a1b421536052653254b150b1b051b7316320) = box19941_31_gram363_run0 :=
  box19941_31_gram363_run0_eq

private def box19941_31_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram363_run0 0 0 3 11 (-103255660246080) false).map Grid.toRows)
private def box19941_31_gram363_left : Option (Grid 12) := box19941_31_gram363_leftRows.map Grid.ofRows
private theorem box19941_31_gram363_left_eq : splitChild? row19941Orientation.signs box19941_31_gram363_run0 0 0 3 11 (-103255660246080) false = box19941_31_gram363_left := by decide +kernel

private def box19941_31_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram363_run0 0 0 3 11 (-103255660246080) true).map Grid.toRows)
private def box19941_31_gram363_right : Option (Grid 12) := box19941_31_gram363_rightRows.map Grid.ofRows
private theorem box19941_31_gram363_right_eq : splitChild? row19941Orientation.signs box19941_31_gram363_run0 0 0 3 11 (-103255660246080) true = box19941_31_gram363_right := by decide +kernel

private def box19941_31_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram363_left.bind (run row19941Orientation.signs 4 0x605250b1b073b731))).map Grid.toRows)
private def box19941_31_gram364_run0 : Option (Grid 12) := box19941_31_gram364_run0Rows.map Grid.ofRows
private theorem box19941_31_gram364_run0_eq : (box19941_31_gram363_left.bind (run row19941Orientation.signs 4 0x605250b1b073b731)) = box19941_31_gram364_run0 := by decide +kernel

private theorem box19941_31_gram364_run : box19941_31_gram363_left.bind (run row19941Orientation.signs 4 0x605250b1b073b731) = box19941_31_gram364_run0 :=
  box19941_31_gram364_run0_eq

private def box19941_31_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram364_run0 0 0 4 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram364_left : Option (Grid 12) := box19941_31_gram364_leftRows.map Grid.ofRows
private theorem box19941_31_gram364_left_eq : splitChild? row19941Orientation.signs box19941_31_gram364_run0 0 0 4 11 (69642018960806) false = box19941_31_gram364_left := by decide +kernel

private def box19941_31_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram364_run0 0 0 4 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram364_right : Option (Grid 12) := box19941_31_gram364_rightRows.map Grid.ofRows
private theorem box19941_31_gram364_right_eq : splitChild? row19941Orientation.signs box19941_31_gram364_run0 0 0 4 11 (69642018960806) true = box19941_31_gram364_right := by decide +kernel

private def box19941_31_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram364_left.bind (run row19941Orientation.signs 32 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b253605250b1b265b6a7a63021306320321060b4b0a32153605264b150b1b671a34140316120321060b4b0a32153b6714351a051a3415341403143ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram365_run0 : Option (Grid 12) := box19941_31_gram365_run0Rows.map Grid.ofRows
private theorem box19941_31_gram365_run0_eq : (box19941_31_gram364_left.bind (run row19941Orientation.signs 32 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b253605250b1b265b6a7a63021306320321060b4b0a32153605264b150b1b671a34140316120321060b4b0a32153b6714351a051a3415341403143ba71baa5b4a1b454b1)) = box19941_31_gram365_run0 := by decide +kernel

private def box19941_31_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram365_run0.bind (run row19941Orientation.signs 19 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b2536052))).map Grid.toRows)
private def box19941_31_gram365_run32 : Option (Grid 12) := box19941_31_gram365_run32Rows.map Grid.ofRows
private theorem box19941_31_gram365_run32_eq : (box19941_31_gram365_run0.bind (run row19941Orientation.signs 19 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b2536052)) = box19941_31_gram365_run32 := by decide +kernel

private theorem box19941_31_gram365_run : box19941_31_gram364_left.bind (run row19941Orientation.signs 51 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b253605250b1b265b6a7a63021306320321060b4b0a32153605264b150b1b671a34140316120321060b4b0a32153b6714351a051a3415341403143ba71baa5b4a1b454b1) = box19941_31_gram365_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b253605250b1b265b6a7a63021306320321060b4b0a32153605264b150b1b671a34140316120321060b4b0a32153b6714351a051a3415341403143ba71baa5b4a1b454b1 box19941_31_gram365_run0_eq (box19941_31_gram365_run32_eq)

def box19941_31_gram365 : Tree 12 := .close 51 0x631061ba63a560b4b6a3b653a65353626152653264b063b0b6306320321021b560b4b253605250b1b265b6a7a63021306320321060b4b0a32153605264b150b1b671a34140316120321060b4b0a32153b6714351a051a3415341403143ba71baa5b4a1b454b1
private theorem box19941_31_gram365_checked : box19941_31_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram364_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram365_run (by decide +kernel)

private def box19941_31_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram364_right.bind (run row19941Orientation.signs 32 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b63061b460b4b654a253653264b1637061b460b4b6a7a63060b4b67163706120321060b4b671a051a3415341703164b0612043ba71baa5b4a1b460b454b140b1b671))).map Grid.toRows)
private def box19941_31_gram366_run0 : Option (Grid 12) := box19941_31_gram366_run0Rows.map Grid.ofRows
private theorem box19941_31_gram366_run0_eq : (box19941_31_gram364_right.bind (run row19941Orientation.signs 32 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b63061b460b4b654a253653264b1637061b460b4b6a7a63060b4b67163706120321060b4b671a051a3415341703164b0612043ba71baa5b4a1b460b454b140b1b671)) = box19941_31_gram366_run0 := by decide +kernel

private def box19941_31_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram366_run0.bind (run row19941Orientation.signs 17 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b630))).map Grid.toRows)
private def box19941_31_gram366_run32 : Option (Grid 12) := box19941_31_gram366_run32Rows.map Grid.ofRows
private theorem box19941_31_gram366_run32_eq : (box19941_31_gram366_run0.bind (run row19941Orientation.signs 17 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b630)) = box19941_31_gram366_run32 := by decide +kernel

private theorem box19941_31_gram366_run : box19941_31_gram364_right.bind (run row19941Orientation.signs 49 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b63061b460b4b654a253653264b1637061b460b4b6a7a63060b4b67163706120321060b4b671a051a3415341703164b0612043ba71baa5b4a1b460b454b140b1b671) = box19941_31_gram366_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b63061b460b4b654a253653264b1637061b460b4b6a7a63060b4b67163706120321060b4b671a051a3415341703164b0612043ba71baa5b4a1b460b454b140b1b671 box19941_31_gram366_run0_eq (box19941_31_gram366_run32_eq)

def box19941_31_gram366 : Tree 12 := .close 49 0x631061ba63a561a560b4b653a6535362653263b032a0a263b6a164b063b061b0b63061b460b4b654a253653264b1637061b460b4b6a7a63060b4b67163706120321060b4b671a051a3415341703164b0612043ba71baa5b4a1b460b454b140b1b671
private theorem box19941_31_gram366_checked : box19941_31_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram364_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram366_run (by decide +kernel)

def box19941_31_gram364 : Tree 12 := .split 4 0x605250b1b073b731 4 11 (69642018960806) box19941_31_gram365 box19941_31_gram366
private theorem box19941_31_gram364_checked : box19941_31_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram363_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram364_run box19941_31_gram364_left_eq box19941_31_gram364_right_eq box19941_31_gram365_checked box19941_31_gram366_checked

private def box19941_31_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram363_right.bind (run row19941Orientation.signs 20 0x546064506540653065206320531060b454b36052653264b143b150b140b1b671b031b73063203210))).map Grid.toRows)
private def box19941_31_gram367_run0 : Option (Grid 12) := box19941_31_gram367_run0Rows.map Grid.ofRows
private theorem box19941_31_gram367_run0_eq : (box19941_31_gram363_right.bind (run row19941Orientation.signs 20 0x546064506540653065206320531060b454b36052653264b143b150b140b1b671b031b73063203210)) = box19941_31_gram367_run0 := by decide +kernel

private theorem box19941_31_gram367_run : box19941_31_gram363_right.bind (run row19941Orientation.signs 20 0x546064506540653065206320531060b454b36052653264b143b150b140b1b671b031b73063203210) = box19941_31_gram367_run0 :=
  box19941_31_gram367_run0_eq

def box19941_31_gram367 : Tree 12 := .close 20 0x546064506540653065206320531060b454b36052653264b143b150b140b1b671b031b73063203210
private theorem box19941_31_gram367_checked : box19941_31_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram363_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram367_run (by decide +kernel)

def box19941_31_gram363 : Tree 12 := .split 26 0x21303210b6a76175a6532153615265324351a341534121306320321075ba71baa5b4a1b421536052653254b150b1b051b7316320 3 11 (-103255660246080) box19941_31_gram364 box19941_31_gram367
private theorem box19941_31_gram363_checked : box19941_31_gram363.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram362_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram363_run box19941_31_gram363_left_eq box19941_31_gram363_right_eq box19941_31_gram364_checked box19941_31_gram367_checked

private def box19941_31_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram362_right.bind (run row19941Orientation.signs 17 0xb6a784b04031a6534351a051a3415341632060526532a5b154b150b1b051b7316320))).map Grid.toRows)
private def box19941_31_gram368_run0 : Option (Grid 12) := box19941_31_gram368_run0Rows.map Grid.ofRows
private theorem box19941_31_gram368_run0_eq : (box19941_31_gram362_right.bind (run row19941Orientation.signs 17 0xb6a784b04031a6534351a051a3415341632060526532a5b154b150b1b051b7316320)) = box19941_31_gram368_run0 := by decide +kernel

private theorem box19941_31_gram368_run : box19941_31_gram362_right.bind (run row19941Orientation.signs 17 0xb6a784b04031a6534351a051a3415341632060526532a5b154b150b1b051b7316320) = box19941_31_gram368_run0 :=
  box19941_31_gram368_run0_eq

private def box19941_31_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram368_run0 0 0 3 11 (-103255660246080) false).map Grid.toRows)
private def box19941_31_gram368_left : Option (Grid 12) := box19941_31_gram368_leftRows.map Grid.ofRows
private theorem box19941_31_gram368_left_eq : splitChild? row19941Orientation.signs box19941_31_gram368_run0 0 0 3 11 (-103255660246080) false = box19941_31_gram368_left := by decide +kernel

private def box19941_31_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram368_run0 0 0 3 11 (-103255660246080) true).map Grid.toRows)
private def box19941_31_gram368_right : Option (Grid 12) := box19941_31_gram368_rightRows.map Grid.ofRows
private theorem box19941_31_gram368_right_eq : splitChild? row19941Orientation.signs box19941_31_gram368_run0 0 0 3 11 (-103255660246080) true = box19941_31_gram368_right := by decide +kernel

private def box19941_31_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram368_left.bind (run row19941Orientation.signs 32 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b980618021303210b6a79076b9749174817380732153605250b19781534190414031a63074ba43ba63b886a761b460b49184a8b387b381b370b3b07364b1a3b1b671b731))).map Grid.toRows)
private def box19941_31_gram369_run0 : Option (Grid 12) := box19941_31_gram369_run0Rows.map Grid.ofRows
private theorem box19941_31_gram369_run0_eq : (box19941_31_gram368_left.bind (run row19941Orientation.signs 32 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b980618021303210b6a79076b9749174817380732153605250b19781534190414031a63074ba43ba63b886a761b460b49184a8b387b381b370b3b07364b1a3b1b671b731)) = box19941_31_gram369_run0 := by decide +kernel

private def box19941_31_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram369_run0.bind (run row19941Orientation.signs 32 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b9806180))).map Grid.toRows)
private def box19941_31_gram369_run32 : Option (Grid 12) := box19941_31_gram369_run32Rows.map Grid.ofRows
private theorem box19941_31_gram369_run32_eq : (box19941_31_gram369_run0.bind (run row19941Orientation.signs 32 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b9806180)) = box19941_31_gram369_run32 := by decide +kernel

private def box19941_31_gram369_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram369_run32.bind (run row19941Orientation.signs 17 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b251))).map Grid.toRows)
private def box19941_31_gram369_run64 : Option (Grid 12) := box19941_31_gram369_run64Rows.map Grid.ofRows
private theorem box19941_31_gram369_run64_eq : (box19941_31_gram369_run32.bind (run row19941Orientation.signs 17 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b251)) = box19941_31_gram369_run64 := by decide +kernel

private theorem box19941_31_gram369_run : box19941_31_gram368_left.bind (run row19941Orientation.signs 81 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b980618021303210b6a79076b9749174817380732153605250b19781534190414031a63074ba43ba63b886a761b460b49184a8b387b381b370b3b07364b1a3b1b671b731) = box19941_31_gram369_run64 :=
  run_from_eq row19941Orientation.signs 32 49 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b980618021303210b6a79076b9749174817380732153605250b19781534190414031a63074ba43ba63b886a761b460b49184a8b387b381b370b3b07364b1a3b1b671b731 box19941_31_gram369_run0_eq (run_from_eq row19941Orientation.signs 32 17 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b9806180 box19941_31_gram369_run32_eq (box19941_31_gram369_run64_eq))

def box19941_31_gram369 : Tree 12 := .close 81 0xb094b08490628490b9809240429660b490849062b63264b192b142b16381b671b2518490b980b94021306120321021b561b4b253906264b192b1b251b980213032104296b26561b460b491749062653292b197816381b671b251904184b0b980618021303210b6a79076b9749174817380732153605250b19781534190414031a63074ba43ba63b886a761b460b49184a8b387b381b370b3b07364b1a3b1b671b731
private theorem box19941_31_gram369_checked : box19941_31_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram368_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram369_run (by decide +kernel)

private def box19941_31_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram368_right.bind (run row19941Orientation.signs 28 0xa36263b0b630321063b8b6a7a3b521b560b4a2b3a653b253a25353626052b63250b1b6715341213063206120321043ba21b5b073b253b251))).map Grid.toRows)
private def box19941_31_gram370_run0 : Option (Grid 12) := box19941_31_gram370_run0Rows.map Grid.ofRows
private theorem box19941_31_gram370_run0_eq : (box19941_31_gram368_right.bind (run row19941Orientation.signs 28 0xa36263b0b630321063b8b6a7a3b521b560b4a2b3a653b253a25353626052b63250b1b6715341213063206120321043ba21b5b073b253b251)) = box19941_31_gram370_run0 := by decide +kernel

private theorem box19941_31_gram370_run : box19941_31_gram368_right.bind (run row19941Orientation.signs 28 0xa36263b0b630321063b8b6a7a3b521b560b4a2b3a653b253a25353626052b63250b1b6715341213063206120321043ba21b5b073b253b251) = box19941_31_gram370_run0 :=
  box19941_31_gram370_run0_eq

def box19941_31_gram370 : Tree 12 := .close 28 0xa36263b0b630321063b8b6a7a3b521b560b4a2b3a653b253a25353626052b63250b1b6715341213063206120321043ba21b5b073b253b251
private theorem box19941_31_gram370_checked : box19941_31_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram368_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram370_run (by decide +kernel)

def box19941_31_gram368 : Tree 12 := .split 17 0xb6a784b04031a6534351a051a3415341632060526532a5b154b150b1b051b7316320 3 11 (-103255660246080) box19941_31_gram369 box19941_31_gram370
private theorem box19941_31_gram368_checked : box19941_31_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram362_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram368_run box19941_31_gram368_left_eq box19941_31_gram368_right_eq box19941_31_gram369_checked box19941_31_gram370_checked

def box19941_31_gram362 : Tree 12 := .split 9 0x6052b07343515341703143ba71baa1b454b1 1 11 (92051113150987) box19941_31_gram363 box19941_31_gram368
private theorem box19941_31_gram362_checked : box19941_31_gram362.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram356_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram362_run box19941_31_gram362_left_eq box19941_31_gram362_right_eq box19941_31_gram363_checked box19941_31_gram368_checked

def box19941_31_gram356 : Tree 12 := .split 9 0x65716120605250b16571b073708187b381b3 4 11 (64039745413261) box19941_31_gram357 box19941_31_gram362
theorem box19941_31_gram356_checked : box19941_31_gram356.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram348_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram356_run box19941_31_gram356_left_eq box19941_31_gram356_right_eq box19941_31_gram357_checked box19941_31_gram362_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
