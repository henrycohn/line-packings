module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box03.Bounds

/-! # Gram checks for row 26365 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_3_gram2_run0 : Option (Grid 12) := box26365_3_gram2_run0Rows.map Grid.ofRows
private theorem box26365_3_gram2_run0_eq : (box26365_3_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_3_gram2_run0 := by decide +kernel

private theorem box26365_3_gram2_run : box26365_3_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_3_gram2_run0 :=
  box26365_3_gram2_run0_eq

private def box26365_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram2_run0 0 0 2 9 (-158156286363845) false).map Grid.toRows)
private def box26365_3_gram2_left : Option (Grid 12) := box26365_3_gram2_leftRows.map Grid.ofRows
private theorem box26365_3_gram2_left_eq : splitChild? row26365Orientation.signs box26365_3_gram2_run0 0 0 2 9 (-158156286363845) false = box26365_3_gram2_left := by decide +kernel

private def box26365_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram2_run0 0 0 2 9 (-158156286363845) true).map Grid.toRows)
private def box26365_3_gram2_right : Option (Grid 12) := box26365_3_gram2_rightRows.map Grid.ofRows
private theorem box26365_3_gram2_right_eq : splitChild? row26365Orientation.signs box26365_3_gram2_run0 0 0 2 9 (-158156286363845) true = box26365_3_gram2_right := by decide +kernel

private def box26365_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram2_left.bind (run row26365Orientation.signs 11 0xa16565a1a261a186a821a16565a1a261a186a821a165))).map Grid.toRows)
private def box26365_3_gram3_run0 : Option (Grid 12) := box26365_3_gram3_run0Rows.map Grid.ofRows
private theorem box26365_3_gram3_run0_eq : (box26365_3_gram2_left.bind (run row26365Orientation.signs 11 0xa16565a1a261a186a821a16565a1a261a186a821a165)) = box26365_3_gram3_run0 := by decide +kernel

private theorem box26365_3_gram3_run : box26365_3_gram2_left.bind (run row26365Orientation.signs 11 0xa16565a1a261a186a821a16565a1a261a186a821a165) = box26365_3_gram3_run0 :=
  box26365_3_gram3_run0_eq

private def box26365_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram3_run0 0 0 2 4 (-148481922023990) false).map Grid.toRows)
private def box26365_3_gram3_left : Option (Grid 12) := box26365_3_gram3_leftRows.map Grid.ofRows
private theorem box26365_3_gram3_left_eq : splitChild? row26365Orientation.signs box26365_3_gram3_run0 0 0 2 4 (-148481922023990) false = box26365_3_gram3_left := by decide +kernel

private def box26365_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram3_run0 0 0 2 4 (-148481922023990) true).map Grid.toRows)
private def box26365_3_gram3_right : Option (Grid 12) := box26365_3_gram3_rightRows.map Grid.ofRows
private theorem box26365_3_gram3_right_eq : splitChild? row26365Orientation.signs box26365_3_gram3_run0 0 0 2 4 (-148481922023990) true = box26365_3_gram3_right := by decide +kernel

private def box26365_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_3_gram4_run0 : Option (Grid 12) := box26365_3_gram4_run0Rows.map Grid.ofRows
private theorem box26365_3_gram4_run0_eq : (box26365_3_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_3_gram4_run0 := by decide +kernel

private theorem box26365_3_gram4_run : box26365_3_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_3_gram4_run0 :=
  box26365_3_gram4_run0_eq

def box26365_3_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_3_gram4_checked : box26365_3_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram4_run (by decide +kernel)

private def box26365_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram3_right.bind (run row26365Orientation.signs 3 0xa261a186a821))).map Grid.toRows)
private def box26365_3_gram5_run0 : Option (Grid 12) := box26365_3_gram5_run0Rows.map Grid.ofRows
private theorem box26365_3_gram5_run0_eq : (box26365_3_gram3_right.bind (run row26365Orientation.signs 3 0xa261a186a821)) = box26365_3_gram5_run0 := by decide +kernel

private theorem box26365_3_gram5_run : box26365_3_gram3_right.bind (run row26365Orientation.signs 3 0xa261a186a821) = box26365_3_gram5_run0 :=
  box26365_3_gram5_run0_eq

private def box26365_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram5_run0 0 0 2 9 (-181710956565045) false).map Grid.toRows)
private def box26365_3_gram5_left : Option (Grid 12) := box26365_3_gram5_leftRows.map Grid.ofRows
private theorem box26365_3_gram5_left_eq : splitChild? row26365Orientation.signs box26365_3_gram5_run0 0 0 2 9 (-181710956565045) false = box26365_3_gram5_left := by decide +kernel

private def box26365_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram5_run0 0 0 2 9 (-181710956565045) true).map Grid.toRows)
private def box26365_3_gram5_right : Option (Grid 12) := box26365_3_gram5_rightRows.map Grid.ofRows
private theorem box26365_3_gram5_right_eq : splitChild? row26365Orientation.signs box26365_3_gram5_run0 0 0 2 9 (-181710956565045) true = box26365_3_gram5_right := by decide +kernel

private theorem box26365_3_gram6_run : box26365_3_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram5_left

private def box26365_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram5_left 0 0 2 4 (-129540525510111) false).map Grid.toRows)
private def box26365_3_gram6_left : Option (Grid 12) := box26365_3_gram6_leftRows.map Grid.ofRows
private theorem box26365_3_gram6_left_eq : splitChild? row26365Orientation.signs box26365_3_gram5_left 0 0 2 4 (-129540525510111) false = box26365_3_gram6_left := by decide +kernel

private def box26365_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram5_left 0 0 2 4 (-129540525510111) true).map Grid.toRows)
private def box26365_3_gram6_right : Option (Grid 12) := box26365_3_gram6_rightRows.map Grid.ofRows
private theorem box26365_3_gram6_right_eq : splitChild? row26365Orientation.signs box26365_3_gram5_left 0 0 2 4 (-129540525510111) true = box26365_3_gram6_right := by decide +kernel

private def box26365_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram6_left.bind (run row26365Orientation.signs 16 0xa16587b265a1b287a18687617642714270427120749260428432a82132402140))).map Grid.toRows)
private def box26365_3_gram7_run0 : Option (Grid 12) := box26365_3_gram7_run0Rows.map Grid.ofRows
private theorem box26365_3_gram7_run0_eq : (box26365_3_gram6_left.bind (run row26365Orientation.signs 16 0xa16587b265a1b287a18687617642714270427120749260428432a82132402140)) = box26365_3_gram7_run0 := by decide +kernel

private theorem box26365_3_gram7_run : box26365_3_gram6_left.bind (run row26365Orientation.signs 16 0xa16587b265a1b287a18687617642714270427120749260428432a82132402140) = box26365_3_gram7_run0 :=
  box26365_3_gram7_run0_eq

private def box26365_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram7_run0 0 0 2 9 (-193488291665645) false).map Grid.toRows)
private def box26365_3_gram7_left : Option (Grid 12) := box26365_3_gram7_leftRows.map Grid.ofRows
private theorem box26365_3_gram7_left_eq : splitChild? row26365Orientation.signs box26365_3_gram7_run0 0 0 2 9 (-193488291665645) false = box26365_3_gram7_left := by decide +kernel

private def box26365_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram7_run0 0 0 2 9 (-193488291665645) true).map Grid.toRows)
private def box26365_3_gram7_right : Option (Grid 12) := box26365_3_gram7_rightRows.map Grid.ofRows
private theorem box26365_3_gram7_right_eq : splitChild? row26365Orientation.signs box26365_3_gram7_run0 0 0 2 9 (-193488291665645) true = box26365_3_gram7_right := by decide +kernel

private def box26365_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram7_left.bind (run row26365Orientation.signs 26 0x82b7b281876182617120b1a6a186b1a56194219476427142b532a82191409130a165a27452937492907291629062964265a1a261))).map Grid.toRows)
private def box26365_3_gram8_run0 : Option (Grid 12) := box26365_3_gram8_run0Rows.map Grid.ofRows
private theorem box26365_3_gram8_run0_eq : (box26365_3_gram7_left.bind (run row26365Orientation.signs 26 0x82b7b281876182617120b1a6a186b1a56194219476427142b532a82191409130a165a27452937492907291629062964265a1a261)) = box26365_3_gram8_run0 := by decide +kernel

private theorem box26365_3_gram8_run : box26365_3_gram7_left.bind (run row26365Orientation.signs 26 0x82b7b281876182617120b1a6a186b1a56194219476427142b532a82191409130a165a27452937492907291629062964265a1a261) = box26365_3_gram8_run0 :=
  box26365_3_gram8_run0_eq

def box26365_3_gram8 : Tree 12 := .close 26 0x82b7b281876182617120b1a6a186b1a56194219476427142b532a82191409130a165a27452937492907291629062964265a1a261
private theorem box26365_3_gram8_checked : box26365_3_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram8_run (by decide +kernel)

private def box26365_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram7_right.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352b53265a18761a2618261a8215321b287a186a1657194619421945293714265a18761a821532191409130a165a274529376927492907291629062964265a1a261))).map Grid.toRows)
private def box26365_3_gram9_run0 : Option (Grid 12) := box26365_3_gram9_run0Rows.map Grid.ofRows
private theorem box26365_3_gram9_run0_eq : (box26365_3_gram7_right.bind (run row26365Orientation.signs 32 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352b53265a18761a2618261a8215321b287a186a1657194619421945293714265a18761a821532191409130a165a274529376927492907291629062964265a1a261)) = box26365_3_gram9_run0 := by decide +kernel

private def box26365_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram9_run0.bind (run row26365Orientation.signs 31 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352))).map Grid.toRows)
private def box26365_3_gram9_run32 : Option (Grid 12) := box26365_3_gram9_run32Rows.map Grid.ofRows
private theorem box26365_3_gram9_run32_eq : (box26365_3_gram9_run0.bind (run row26365Orientation.signs 31 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352)) = box26365_3_gram9_run32 := by decide +kernel

private theorem box26365_3_gram9_run : box26365_3_gram7_right.bind (run row26365Orientation.signs 63 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352b53265a18761a2618261a8215321b287a186a1657194619421945293714265a18761a821532191409130a165a274529376927492907291629062964265a1a261) = box26365_3_gram9_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352b53265a18761a2618261a8215321b287a186a1657194619421945293714265a18761a821532191409130a165a274529376927492907291629062964265a1a261 box26365_3_gram9_run0_eq (box26365_3_gram9_run32_eq)

def box26365_3_gram9 : Tree 12 := .close 63 0x82b7b28182b7b1a5b1a4b483b382b532b281b321b287b1a6a186b1a5a16587b2b382b352b53265a1b281a8215321b287b1a6a186b1a5a165529387b2b352b53265a18761a2618261a8215321b287a186a1657194619421945293714265a18761a821532191409130a165a274529376927492907291629062964265a1a261
private theorem box26365_3_gram9_checked : box26365_3_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram9_run (by decide +kernel)

def box26365_3_gram7 : Tree 12 := .split 16 0xa16587b265a1b287a18687617642714270427120749260428432a82132402140 2 9 (-193488291665645) box26365_3_gram8 box26365_3_gram9
private theorem box26365_3_gram7_checked : box26365_3_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram7_run box26365_3_gram7_left_eq box26365_3_gram7_right_eq box26365_3_gram8_checked box26365_3_gram9_checked

private def box26365_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram6_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_3_gram10_run0 : Option (Grid 12) := box26365_3_gram10_run0Rows.map Grid.ofRows
private theorem box26365_3_gram10_run0_eq : (box26365_3_gram6_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_3_gram10_run0 := by decide +kernel

private theorem box26365_3_gram10_run : box26365_3_gram6_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_3_gram10_run0 :=
  box26365_3_gram10_run0_eq

private def box26365_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram10_run0 0 0 2 9 (-193488291665645) false).map Grid.toRows)
private def box26365_3_gram10_left : Option (Grid 12) := box26365_3_gram10_leftRows.map Grid.ofRows
private theorem box26365_3_gram10_left_eq : splitChild? row26365Orientation.signs box26365_3_gram10_run0 0 0 2 9 (-193488291665645) false = box26365_3_gram10_left := by decide +kernel

private def box26365_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram10_run0 0 0 2 9 (-193488291665645) true).map Grid.toRows)
private def box26365_3_gram10_right : Option (Grid 12) := box26365_3_gram10_rightRows.map Grid.ofRows
private theorem box26365_3_gram10_right_eq : splitChild? row26365Orientation.signs box26365_3_gram10_run0 0 0 2 9 (-193488291665645) true = box26365_3_gram10_right := by decide +kernel

private def box26365_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram10_left.bind (run row26365Orientation.signs 32 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b082916265a18761a26182618061a8218460b287a1866194219460428761a8219140714091307120a16560746593b0729072764271429042704263405293749290729642))).map Grid.toRows)
private def box26365_3_gram11_run0 : Option (Grid 12) := box26365_3_gram11_run0Rows.map Grid.ofRows
private theorem box26365_3_gram11_run0_eq : (box26365_3_gram10_left.bind (run row26365Orientation.signs 32 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b082916265a18761a26182618061a8218460b287a1866194219460428761a8219140714091307120a16560746593b0729072764271429042704263405293749290729642)) = box26365_3_gram11_run0 := by decide +kernel

private def box26365_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram11_run0.bind (run row26365Orientation.signs 31 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b0829162))).map Grid.toRows)
private def box26365_3_gram11_run32 : Option (Grid 12) := box26365_3_gram11_run32Rows.map Grid.ofRows
private theorem box26365_3_gram11_run32_eq : (box26365_3_gram11_run0.bind (run row26365Orientation.signs 31 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b0829162)) = box26365_3_gram11_run32 := by decide +kernel

private theorem box26365_3_gram11_run : box26365_3_gram10_left.bind (run row26365Orientation.signs 63 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b082916265a18761a26182618061a8218460b287a1866194219460428761a8219140714091307120a16560746593b0729072764271429042704263405293749290729642) = box26365_3_gram11_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b082916265a18761a26182618061a8218460b287a1866194219460428761a8219140714091307120a16560746593b0729072764271429042704263405293749290729642 box26365_3_gram11_run0_eq (box26365_3_gram11_run32_eq)

def box26365_3_gram11 : Tree 12 := .close 63 0xb982b972b2818261985198ba85bab29781a6b1a591a5a165b972b53265a1a8618561a951a8218521b980b287a186a16561949864804387b2b382b082916265a18761a26182618061a8218460b287a1866194219460428761a8219140714091307120a16560746593b0729072764271429042704263405293749290729642
private theorem box26365_3_gram11_checked : box26365_3_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram11_run (by decide +kernel)

private def box26365_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram10_right.bind (run row26365Orientation.signs 32 0xb172b132b281b3213240b1a6a186b1a5a165b382a8427142b53265a152a1a2618261324153212140b287a18671946194219487648460914091306094904252937692749290729642))).map Grid.toRows)
private def box26365_3_gram12_run0 : Option (Grid 12) := box26365_3_gram12_run0Rows.map Grid.ofRows
private theorem box26365_3_gram12_run0_eq : (box26365_3_gram10_right.bind (run row26365Orientation.signs 32 0xb172b132b281b3213240b1a6a186b1a5a165b382a8427142b53265a152a1a2618261324153212140b287a18671946194219487648460914091306094904252937692749290729642)) = box26365_3_gram12_run0 := by decide +kernel

private def box26365_3_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram12_run0.bind (run row26365Orientation.signs 4 0xb172b132b281b321))).map Grid.toRows)
private def box26365_3_gram12_run32 : Option (Grid 12) := box26365_3_gram12_run32Rows.map Grid.ofRows
private theorem box26365_3_gram12_run32_eq : (box26365_3_gram12_run0.bind (run row26365Orientation.signs 4 0xb172b132b281b321)) = box26365_3_gram12_run32 := by decide +kernel

private theorem box26365_3_gram12_run : box26365_3_gram10_right.bind (run row26365Orientation.signs 36 0xb172b132b281b3213240b1a6a186b1a5a165b382a8427142b53265a152a1a2618261324153212140b287a18671946194219487648460914091306094904252937692749290729642) = box26365_3_gram12_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xb172b132b281b3213240b1a6a186b1a5a165b382a8427142b53265a152a1a2618261324153212140b287a18671946194219487648460914091306094904252937692749290729642 box26365_3_gram12_run0_eq (box26365_3_gram12_run32_eq)

def box26365_3_gram12 : Tree 12 := .close 36 0xb172b132b281b3213240b1a6a186b1a5a165b382a8427142b53265a152a1a2618261324153212140b287a18671946194219487648460914091306094904252937692749290729642
private theorem box26365_3_gram12_checked : box26365_3_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram12_run (by decide +kernel)

def box26365_3_gram10 : Tree 12 := .split 2 0x70427492 2 9 (-193488291665645) box26365_3_gram11 box26365_3_gram12
private theorem box26365_3_gram10_checked : box26365_3_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram10_run box26365_3_gram10_left_eq box26365_3_gram10_right_eq box26365_3_gram11_checked box26365_3_gram12_checked

def box26365_3_gram6 : Tree 12 := .split 0 0x0 2 4 (-129540525510111) box26365_3_gram7 box26365_3_gram10
private theorem box26365_3_gram6_checked : box26365_3_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram6_run box26365_3_gram6_left_eq box26365_3_gram6_right_eq box26365_3_gram7_checked box26365_3_gram10_checked

private def box26365_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram5_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_3_gram13_run0 : Option (Grid 12) := box26365_3_gram13_run0Rows.map Grid.ofRows
private theorem box26365_3_gram13_run0_eq : (box26365_3_gram5_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_3_gram13_run0 := by decide +kernel

private theorem box26365_3_gram13_run : box26365_3_gram5_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_3_gram13_run0 :=
  box26365_3_gram13_run0_eq

private def box26365_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram13_run0 0 0 2 4 (-129540525510111) false).map Grid.toRows)
private def box26365_3_gram13_left : Option (Grid 12) := box26365_3_gram13_leftRows.map Grid.ofRows
private theorem box26365_3_gram13_left_eq : splitChild? row26365Orientation.signs box26365_3_gram13_run0 0 0 2 4 (-129540525510111) false = box26365_3_gram13_left := by decide +kernel

private def box26365_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram13_run0 0 0 2 4 (-129540525510111) true).map Grid.toRows)
private def box26365_3_gram13_right : Option (Grid 12) := box26365_3_gram13_rightRows.map Grid.ofRows
private theorem box26365_3_gram13_right_eq : splitChild? row26365Orientation.signs box26365_3_gram13_run0 0 0 2 4 (-129540525510111) true = box26365_3_gram13_right := by decide +kernel

private def box26365_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram13_left.bind (run row26365Orientation.signs 32 0xa16587b265a1a2515321b287a186a165529387b265a1a821b287a186a16565a18761a82153219140a1657642714265a1a251904191307120a1865293749290727042a82132402140))).map Grid.toRows)
private def box26365_3_gram14_run0 : Option (Grid 12) := box26365_3_gram14_run0Rows.map Grid.ofRows
private theorem box26365_3_gram14_run0_eq : (box26365_3_gram13_left.bind (run row26365Orientation.signs 32 0xa16587b265a1a2515321b287a186a165529387b265a1a821b287a186a16565a18761a82153219140a1657642714265a1a251904191307120a1865293749290727042a82132402140)) = box26365_3_gram14_run0 := by decide +kernel

private def box26365_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram14_run0.bind (run row26365Orientation.signs 4 0xa16587b265a1a251))).map Grid.toRows)
private def box26365_3_gram14_run32 : Option (Grid 12) := box26365_3_gram14_run32Rows.map Grid.ofRows
private theorem box26365_3_gram14_run32_eq : (box26365_3_gram14_run0.bind (run row26365Orientation.signs 4 0xa16587b265a1a251)) = box26365_3_gram14_run32 := by decide +kernel

private theorem box26365_3_gram14_run : box26365_3_gram13_left.bind (run row26365Orientation.signs 36 0xa16587b265a1a2515321b287a186a165529387b265a1a821b287a186a16565a18761a82153219140a1657642714265a1a251904191307120a1865293749290727042a82132402140) = box26365_3_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xa16587b265a1a2515321b287a186a165529387b265a1a821b287a186a16565a18761a82153219140a1657642714265a1a251904191307120a1865293749290727042a82132402140 box26365_3_gram14_run0_eq (box26365_3_gram14_run32_eq)

private def box26365_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram14_run32 0 0 2 9 (-169933621464445) false).map Grid.toRows)
private def box26365_3_gram14_left : Option (Grid 12) := box26365_3_gram14_leftRows.map Grid.ofRows
private theorem box26365_3_gram14_left_eq : splitChild? row26365Orientation.signs box26365_3_gram14_run32 0 0 2 9 (-169933621464445) false = box26365_3_gram14_left := by decide +kernel

private def box26365_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram14_run32 0 0 2 9 (-169933621464445) true).map Grid.toRows)
private def box26365_3_gram14_right : Option (Grid 12) := box26365_3_gram14_rightRows.map Grid.ofRows
private theorem box26365_3_gram14_right_eq : splitChild? row26365Orientation.signs box26365_3_gram14_run32 0 0 2 9 (-169933621464445) true = box26365_3_gram14_right := by decide +kernel

private def box26365_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram14_left.bind (run row26365Orientation.signs 32 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2b352a742b53265a18761a251a8215321b2877196a186a16521945293714265a18761a251a821532191407196a186a16521945293769274929072964265a1a821))).map Grid.toRows)
private def box26365_3_gram15_run0 : Option (Grid 12) := box26365_3_gram15_run0Rows.map Grid.ofRows
private theorem box26365_3_gram15_run0_eq : (box26365_3_gram14_left.bind (run row26365Orientation.signs 32 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2b352a742b53265a18761a251a8215321b2877196a186a16521945293714265a18761a251a821532191407196a186a16521945293769274929072964265a1a821)) = box26365_3_gram15_run0 := by decide +kernel

private def box26365_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram15_run0.bind (run row26365Orientation.signs 32 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2))).map Grid.toRows)
private def box26365_3_gram15_run32 : Option (Grid 12) := box26365_3_gram15_run32Rows.map Grid.ofRows
private theorem box26365_3_gram15_run32_eq : (box26365_3_gram15_run0.bind (run row26365Orientation.signs 32 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2)) = box26365_3_gram15_run32 := by decide +kernel

private def box26365_3_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram15_run32.bind (run row26365Orientation.signs 3 0x8231321021b8))).map Grid.toRows)
private def box26365_3_gram15_run64 : Option (Grid 12) := box26365_3_gram15_run64Rows.map Grid.ofRows
private theorem box26365_3_gram15_run64_eq : (box26365_3_gram15_run32.bind (run row26365Orientation.signs 3 0x8231321021b8)) = box26365_3_gram15_run64 := by decide +kernel

private theorem box26365_3_gram15_run : box26365_3_gram14_left.bind (run row26365Orientation.signs 67 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2b352a742b53265a18761a251a8215321b2877196a186a16521945293714265a18761a251a821532191407196a186a16521945293769274929072964265a1a821) = box26365_3_gram15_run64 :=
  run_from_eq row26365Orientation.signs 32 35 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2b352a742b53265a18761a251a8215321b2877196a186a16521945293714265a18761a251a821532191407196a186a16521945293769274929072964265a1a821 box26365_3_gram15_run0_eq (run_from_eq row26365Orientation.signs 32 3 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2 box26365_3_gram15_run32_eq (box26365_3_gram15_run64_eq))

def box26365_3_gram15 : Tree 12 := .close 67 0x8231321021b882b7b297b1a5b9728152b932b532b28152818761b32185bab287a186b1a5a16587b2b382b3528152b53265a15281a821532185baa297b287a186a165529387b2b352a742b53265a18761a251a8215321b2877196a186a16521945293714265a18761a251a821532191407196a186a16521945293769274929072964265a1a821
private theorem box26365_3_gram15_checked : box26365_3_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram15_run (by decide +kernel)

private def box26365_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram14_right.bind (run row26365Orientation.signs 30 0x82b7b28552938253b582b53285325281876185ba82a6b532a251a8215321b2877196a18621948761a251a8219140a2977196529376929072a7429642))).map Grid.toRows)
private def box26365_3_gram16_run0 : Option (Grid 12) := box26365_3_gram16_run0Rows.map Grid.ofRows
private theorem box26365_3_gram16_run0_eq : (box26365_3_gram14_right.bind (run row26365Orientation.signs 30 0x82b7b28552938253b582b53285325281876185ba82a6b532a251a8215321b2877196a18621948761a251a8219140a2977196529376929072a7429642)) = box26365_3_gram16_run0 := by decide +kernel

private theorem box26365_3_gram16_run : box26365_3_gram14_right.bind (run row26365Orientation.signs 30 0x82b7b28552938253b582b53285325281876185ba82a6b532a251a8215321b2877196a18621948761a251a8219140a2977196529376929072a7429642) = box26365_3_gram16_run0 :=
  box26365_3_gram16_run0_eq

def box26365_3_gram16 : Tree 12 := .close 30 0x82b7b28552938253b582b53285325281876185ba82a6b532a251a8215321b2877196a18621948761a251a8219140a2977196529376929072a7429642
private theorem box26365_3_gram16_checked : box26365_3_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram16_run (by decide +kernel)

def box26365_3_gram14 : Tree 12 := .split 36 0xa16587b265a1a2515321b287a186a165529387b265a1a821b287a186a16565a18761a82153219140a1657642714265a1a251904191307120a1865293749290727042a82132402140 2 9 (-169933621464445) box26365_3_gram15 box26365_3_gram16
private theorem box26365_3_gram14_checked : box26365_3_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram14_run box26365_3_gram14_left_eq box26365_3_gram14_right_eq box26365_3_gram15_checked box26365_3_gram16_checked

private def box26365_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram13_right.bind (run row26365Orientation.signs 3 0x704263407492))).map Grid.toRows)
private def box26365_3_gram17_run0 : Option (Grid 12) := box26365_3_gram17_run0Rows.map Grid.ofRows
private theorem box26365_3_gram17_run0_eq : (box26365_3_gram13_right.bind (run row26365Orientation.signs 3 0x704263407492)) = box26365_3_gram17_run0 := by decide +kernel

private theorem box26365_3_gram17_run : box26365_3_gram13_right.bind (run row26365Orientation.signs 3 0x704263407492) = box26365_3_gram17_run0 :=
  box26365_3_gram17_run0_eq

private def box26365_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram17_run0 0 0 2 9 (-169933621464445) false).map Grid.toRows)
private def box26365_3_gram17_left : Option (Grid 12) := box26365_3_gram17_leftRows.map Grid.ofRows
private theorem box26365_3_gram17_left_eq : splitChild? row26365Orientation.signs box26365_3_gram17_run0 0 0 2 9 (-169933621464445) false = box26365_3_gram17_left := by decide +kernel

private def box26365_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram17_run0 0 0 2 9 (-169933621464445) true).map Grid.toRows)
private def box26365_3_gram17_right : Option (Grid 12) := box26365_3_gram17_rightRows.map Grid.ofRows
private theorem box26365_3_gram17_right_eq : splitChild? row26365Orientation.signs box26365_3_gram17_run0 0 0 2 9 (-169933621464445) true = box26365_3_gram17_right := by decide +kernel

private def box26365_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram17_left.bind (run row26365Orientation.signs 32 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a16561942194529365a1a82193409140a186619421949042a2619041a82191409130a186a165659390727042a8216340a16563946094a27460746593769274929642))).map Grid.toRows)
private def box26365_3_gram18_run0 : Option (Grid 12) := box26365_3_gram18_run0Rows.map Grid.ofRows
private theorem box26365_3_gram18_run0_eq : (box26365_3_gram17_left.bind (run row26365Orientation.signs 32 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a16561942194529365a1a82193409140a186619421949042a2619041a82191409130a186a165659390727042a8216340a16563946094a27460746593769274929642)) = box26365_3_gram18_run0 := by decide +kernel

private def box26365_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram18_run0.bind (run row26365Orientation.signs 16 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a165))).map Grid.toRows)
private def box26365_3_gram18_run32 : Option (Grid 12) := box26365_3_gram18_run32Rows.map Grid.ofRows
private theorem box26365_3_gram18_run32_eq : (box26365_3_gram18_run0.bind (run row26365Orientation.signs 16 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a165)) = box26365_3_gram18_run32 := by decide +kernel

private theorem box26365_3_gram18_run : box26365_3_gram17_left.bind (run row26365Orientation.signs 48 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a16561942194529365a1a82193409140a186619421949042a2619041a82191409130a186a165659390727042a8216340a16563946094a27460746593769274929642) = box26365_3_gram18_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a16561942194529365a1a82193409140a186619421949042a2619041a82191409130a186a165659390727042a8216340a16563946094a27460746593769274929642 box26365_3_gram18_run0_eq (box26365_3_gram18_run32_eq)

def box26365_3_gram18 : Tree 12 := .close 48 0x8321321081a621a661a5a195a962a842a2618261a951a25165212140a186a16561942194529365a1a82193409140a186619421949042a2619041a82191409130a186a165659390727042a8216340a16563946094a27460746593769274929642
private theorem box26365_3_gram18_checked : box26365_3_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram18_run (by decide +kernel)

private def box26365_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram17_right.bind (run row26365Orientation.signs 29 0xa162a15252a1a261a2512140a186a195619421945293a951a821934091409042a1866194219490727042a82191409130a297a764749290729642))).map Grid.toRows)
private def box26365_3_gram19_run0 : Option (Grid 12) := box26365_3_gram19_run0Rows.map Grid.ofRows
private theorem box26365_3_gram19_run0_eq : (box26365_3_gram17_right.bind (run row26365Orientation.signs 29 0xa162a15252a1a261a2512140a186a195619421945293a951a821934091409042a1866194219490727042a82191409130a297a764749290729642)) = box26365_3_gram19_run0 := by decide +kernel

private theorem box26365_3_gram19_run : box26365_3_gram17_right.bind (run row26365Orientation.signs 29 0xa162a15252a1a261a2512140a186a195619421945293a951a821934091409042a1866194219490727042a82191409130a297a764749290729642) = box26365_3_gram19_run0 :=
  box26365_3_gram19_run0_eq

def box26365_3_gram19 : Tree 12 := .close 29 0xa162a15252a1a261a2512140a186a195619421945293a951a821934091409042a1866194219490727042a82191409130a297a764749290729642
private theorem box26365_3_gram19_checked : box26365_3_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram19_run (by decide +kernel)

def box26365_3_gram17 : Tree 12 := .split 3 0x704263407492 2 9 (-169933621464445) box26365_3_gram18 box26365_3_gram19
private theorem box26365_3_gram17_checked : box26365_3_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram17_run box26365_3_gram17_left_eq box26365_3_gram17_right_eq box26365_3_gram18_checked box26365_3_gram19_checked

def box26365_3_gram13 : Tree 12 := .split 1 0x7492 2 4 (-129540525510111) box26365_3_gram14 box26365_3_gram17
private theorem box26365_3_gram13_checked : box26365_3_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram13_run box26365_3_gram13_left_eq box26365_3_gram13_right_eq box26365_3_gram14_checked box26365_3_gram17_checked

def box26365_3_gram5 : Tree 12 := .split 3 0xa261a186a821 2 9 (-181710956565045) box26365_3_gram6 box26365_3_gram13
private theorem box26365_3_gram5_checked : box26365_3_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram5_run box26365_3_gram5_left_eq box26365_3_gram5_right_eq box26365_3_gram6_checked box26365_3_gram13_checked

def box26365_3_gram3 : Tree 12 := .split 11 0xa16565a1a261a186a821a16565a1a261a186a821a165 2 4 (-148481922023990) box26365_3_gram4 box26365_3_gram5
private theorem box26365_3_gram3_checked : box26365_3_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram3_run box26365_3_gram3_left_eq box26365_3_gram3_right_eq box26365_3_gram4_checked box26365_3_gram5_checked

private theorem box26365_3_gram20_run : box26365_3_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram2_right

private def box26365_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram2_right 0 0 2 4 (-148481922023990) false).map Grid.toRows)
private def box26365_3_gram20_left : Option (Grid 12) := box26365_3_gram20_leftRows.map Grid.ofRows
private theorem box26365_3_gram20_left_eq : splitChild? row26365Orientation.signs box26365_3_gram2_right 0 0 2 4 (-148481922023990) false = box26365_3_gram20_left := by decide +kernel

private def box26365_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram2_right 0 0 2 4 (-148481922023990) true).map Grid.toRows)
private def box26365_3_gram20_right : Option (Grid 12) := box26365_3_gram20_rightRows.map Grid.ofRows
private theorem box26365_3_gram20_right_eq : splitChild? row26365Orientation.signs box26365_3_gram2_right 0 0 2 4 (-148481922023990) true = box26365_3_gram20_right := by decide +kernel

private def box26365_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram20_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_3_gram21_run0 : Option (Grid 12) := box26365_3_gram21_run0Rows.map Grid.ofRows
private theorem box26365_3_gram21_run0_eq : (box26365_3_gram20_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_3_gram21_run0 := by decide +kernel

private theorem box26365_3_gram21_run : box26365_3_gram20_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_3_gram21_run0 :=
  box26365_3_gram21_run0_eq

def box26365_3_gram21 : Tree 12 := .close 1 0x4120
private theorem box26365_3_gram21_checked : box26365_3_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram21_run (by decide +kernel)

private theorem box26365_3_gram22_run : box26365_3_gram20_right.bind (run row26365Orientation.signs 0 0x0) = box26365_3_gram20_right :=
  run_from_zero row26365Orientation.signs 0 box26365_3_gram20_right

private def box26365_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram20_right 0 0 2 9 (-134601616162645) false).map Grid.toRows)
private def box26365_3_gram22_left : Option (Grid 12) := box26365_3_gram22_leftRows.map Grid.ofRows
private theorem box26365_3_gram22_left_eq : splitChild? row26365Orientation.signs box26365_3_gram20_right 0 0 2 9 (-134601616162645) false = box26365_3_gram22_left := by decide +kernel

private def box26365_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram20_right 0 0 2 9 (-134601616162645) true).map Grid.toRows)
private def box26365_3_gram22_right : Option (Grid 12) := box26365_3_gram22_rightRows.map Grid.ofRows
private theorem box26365_3_gram22_right_eq : splitChild? row26365Orientation.signs box26365_3_gram20_right 0 0 2 9 (-134601616162645) true = box26365_3_gram22_right := by decide +kernel

private def box26365_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram22_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a16565a1a186a821a297a165529374929132))).map Grid.toRows)
private def box26365_3_gram23_run0 : Option (Grid 12) := box26365_3_gram23_run0Rows.map Grid.ofRows
private theorem box26365_3_gram23_run0_eq : (box26365_3_gram22_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a261a951a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a16565a1a186a821a297a165529374929132)) = box26365_3_gram23_run0 := by decide +kernel

private def box26365_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram23_run0.bind (run row26365Orientation.signs 9 0xa297a186a16565a1a261a951a821a186a165))).map Grid.toRows)
private def box26365_3_gram23_run32 : Option (Grid 12) := box26365_3_gram23_run32Rows.map Grid.ofRows
private theorem box26365_3_gram23_run32_eq : (box26365_3_gram23_run0.bind (run row26365Orientation.signs 9 0xa297a186a16565a1a261a951a821a186a165)) = box26365_3_gram23_run32 := by decide +kernel

private theorem box26365_3_gram23_run : box26365_3_gram22_left.bind (run row26365Orientation.signs 41 0xa297a186a16565a1a261a951a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a16565a1a186a821a297a165529374929132) = box26365_3_gram23_run32 :=
  run_from_eq row26365Orientation.signs 32 9 0xa297a186a16565a1a261a951a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a16565a1a186a821a297a165529374929132 box26365_3_gram23_run0_eq (box26365_3_gram23_run32_eq)

private def box26365_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram23_run32 0 0 2 4 (-129540525510111) false).map Grid.toRows)
private def box26365_3_gram23_left : Option (Grid 12) := box26365_3_gram23_leftRows.map Grid.ofRows
private theorem box26365_3_gram23_left_eq : splitChild? row26365Orientation.signs box26365_3_gram23_run32 0 0 2 4 (-129540525510111) false = box26365_3_gram23_left := by decide +kernel

private def box26365_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram23_run32 0 0 2 4 (-129540525510111) true).map Grid.toRows)
private def box26365_3_gram23_right : Option (Grid 12) := box26365_3_gram23_rightRows.map Grid.ofRows
private theorem box26365_3_gram23_right_eq : splitChild? row26365Orientation.signs box26365_3_gram23_run32 0 0 2 4 (-129540525510111) true = box26365_3_gram23_right := by decide +kernel

private def box26365_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram23_left.bind (run row26365Orientation.signs 32 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321a297b287a186a1655293709265a18761a951a2519041a8215321914091307120a2977196a186a16552937692907296427142704265a1a951a251a82132402140))).map Grid.toRows)
private def box26365_3_gram24_run0 : Option (Grid 12) := box26365_3_gram24_run0Rows.map Grid.ofRows
private theorem box26365_3_gram24_run0_eq : (box26365_3_gram23_left.bind (run row26365Orientation.signs 32 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321a297b287a186a1655293709265a18761a951a2519041a8215321914091307120a2977196a186a16552937692907296427142704265a1a951a251a82132402140)) = box26365_3_gram24_run0 := by decide +kernel

private def box26365_3_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram24_run0.bind (run row26365Orientation.signs 32 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321))).map Grid.toRows)
private def box26365_3_gram24_run32 : Option (Grid 12) := box26365_3_gram24_run32Rows.map Grid.ofRows
private theorem box26365_3_gram24_run32_eq : (box26365_3_gram24_run0.bind (run row26365Orientation.signs 32 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321)) = box26365_3_gram24_run32 := by decide +kernel

private def box26365_3_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram24_run32.bind (run row26365Orientation.signs 8 0x8532528182515321321085ba21b8b297))).map Grid.toRows)
private def box26365_3_gram24_run64 : Option (Grid 12) := box26365_3_gram24_run64Rows.map Grid.ofRows
private theorem box26365_3_gram24_run64_eq : (box26365_3_gram24_run32.bind (run row26365Orientation.signs 8 0x8532528182515321321085ba21b8b297)) = box26365_3_gram24_run64 := by decide +kernel

private theorem box26365_3_gram24_run : box26365_3_gram23_left.bind (run row26365Orientation.signs 72 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321a297b287a186a1655293709265a18761a951a2519041a8215321914091307120a2977196a186a16552937692907296427142704265a1a951a251a82132402140) = box26365_3_gram24_run64 :=
  run_from_eq row26365Orientation.signs 32 40 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321a297b287a186a1655293709265a18761a951a2519041a8215321914091307120a2977196a186a16552937692907296427142704265a1a951a251a82132402140 box26365_3_gram24_run0_eq (run_from_eq row26365Orientation.signs 32 8 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321 box26365_3_gram24_run32_eq (box26365_3_gram24_run64_eq))

def box26365_3_gram24 : Tree 12 := .close 72 0x8532528182515321321085ba21b8b29782a6b1a5a165b932b53265a1a251a8215321b297a29782a6a1655293b382b93265a1a951a25153219140b29782a6a186a16552939072b93265a1a251a8215321a297b287a186a1655293709265a18761a951a2519041a8215321914091307120a2977196a186a16552937692907296427142704265a1a951a251a82132402140
private theorem box26365_3_gram24_checked : box26365_3_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram24_run (by decide +kernel)

private def box26365_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram23_right.bind (run row26365Orientation.signs 1 0x7042))).map Grid.toRows)
private def box26365_3_gram25_run0 : Option (Grid 12) := box26365_3_gram25_run0Rows.map Grid.ofRows
private theorem box26365_3_gram25_run0_eq : (box26365_3_gram23_right.bind (run row26365Orientation.signs 1 0x7042)) = box26365_3_gram25_run0 := by decide +kernel

private theorem box26365_3_gram25_run : box26365_3_gram23_right.bind (run row26365Orientation.signs 1 0x7042) = box26365_3_gram25_run0 :=
  box26365_3_gram25_run0_eq

private def box26365_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram25_run0 0 0 2 9 (-146378951263245) false).map Grid.toRows)
private def box26365_3_gram25_left : Option (Grid 12) := box26365_3_gram25_leftRows.map Grid.ofRows
private theorem box26365_3_gram25_left_eq : splitChild? row26365Orientation.signs box26365_3_gram25_run0 0 0 2 9 (-146378951263245) false = box26365_3_gram25_left := by decide +kernel

private def box26365_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram25_run0 0 0 2 9 (-146378951263245) true).map Grid.toRows)
private def box26365_3_gram25_right : Option (Grid 12) := box26365_3_gram25_rightRows.map Grid.ofRows
private theorem box26365_3_gram25_right_eq : splitChild? row26365Orientation.signs box26365_3_gram25_run0 0 0 2 9 (-146378951263245) true = box26365_3_gram25_right := by decide +kernel

private def box26365_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram25_left.bind (run row26365Orientation.signs 19 0xa186a821a297a165a74265a1a251a1869072a8219130a2977096529376927492609290729642))).map Grid.toRows)
private def box26365_3_gram26_run0 : Option (Grid 12) := box26365_3_gram26_run0Rows.map Grid.ofRows
private theorem box26365_3_gram26_run0_eq : (box26365_3_gram25_left.bind (run row26365Orientation.signs 19 0xa186a821a297a165a74265a1a251a1869072a8219130a2977096529376927492609290729642)) = box26365_3_gram26_run0 := by decide +kernel

private theorem box26365_3_gram26_run : box26365_3_gram25_left.bind (run row26365Orientation.signs 19 0xa186a821a297a165a74265a1a251a1869072a8219130a2977096529376927492609290729642) = box26365_3_gram26_run0 :=
  box26365_3_gram26_run0_eq

private def box26365_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram26_run0 0 0 2 4 (-120069827253172) false).map Grid.toRows)
private def box26365_3_gram26_left : Option (Grid 12) := box26365_3_gram26_leftRows.map Grid.ofRows
private theorem box26365_3_gram26_left_eq : splitChild? row26365Orientation.signs box26365_3_gram26_run0 0 0 2 4 (-120069827253172) false = box26365_3_gram26_left := by decide +kernel

private def box26365_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram26_run0 0 0 2 4 (-120069827253172) true).map Grid.toRows)
private def box26365_3_gram26_right : Option (Grid 12) := box26365_3_gram26_rightRows.map Grid.ofRows
private theorem box26365_3_gram26_right_eq : splitChild? row26365Orientation.signs box26365_3_gram26_run0 0 0 2 4 (-120069827253172) true = box26365_3_gram26_right := by decide +kernel

private def box26365_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram26_left.bind (run row26365Orientation.signs 9 0x9042904191a59072a96296427042a2512140))).map Grid.toRows)
private def box26365_3_gram27_run0 : Option (Grid 12) := box26365_3_gram27_run0Rows.map Grid.ofRows
private theorem box26365_3_gram27_run0_eq : (box26365_3_gram26_left.bind (run row26365Orientation.signs 9 0x9042904191a59072a96296427042a2512140)) = box26365_3_gram27_run0 := by decide +kernel

private theorem box26365_3_gram27_run : box26365_3_gram26_left.bind (run row26365Orientation.signs 9 0x9042904191a59072a96296427042a2512140) = box26365_3_gram27_run0 :=
  box26365_3_gram27_run0_eq

def box26365_3_gram27 : Tree 12 := .close 9 0x9042904191a59072a96296427042a2512140
private theorem box26365_3_gram27_checked : box26365_3_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram27_run (by decide +kernel)

private def box26365_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram26_right.bind (run row26365Orientation.signs 3 0x209490429240))).map Grid.toRows)
private def box26365_3_gram28_run0 : Option (Grid 12) := box26365_3_gram28_run0Rows.map Grid.ofRows
private theorem box26365_3_gram28_run0_eq : (box26365_3_gram26_right.bind (run row26365Orientation.signs 3 0x209490429240)) = box26365_3_gram28_run0 := by decide +kernel

private theorem box26365_3_gram28_run : box26365_3_gram26_right.bind (run row26365Orientation.signs 3 0x209490429240) = box26365_3_gram28_run0 :=
  box26365_3_gram28_run0_eq

def box26365_3_gram28 : Tree 12 := .close 3 0x209490429240
private theorem box26365_3_gram28_checked : box26365_3_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram28_run (by decide +kernel)

def box26365_3_gram26 : Tree 12 := .split 19 0xa186a821a297a165a74265a1a251a1869072a8219130a2977096529376927492609290729642 2 4 (-120069827253172) box26365_3_gram27 box26365_3_gram28
private theorem box26365_3_gram26_checked : box26365_3_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram25_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram26_run box26365_3_gram26_left_eq box26365_3_gram26_right_eq box26365_3_gram27_checked box26365_3_gram28_checked

private def box26365_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram25_right.bind (run row26365Orientation.signs 9 0x942090429240907270967692609290729642))).map Grid.toRows)
private def box26365_3_gram29_run0 : Option (Grid 12) := box26365_3_gram29_run0Rows.map Grid.ofRows
private theorem box26365_3_gram29_run0_eq : (box26365_3_gram25_right.bind (run row26365Orientation.signs 9 0x942090429240907270967692609290729642)) = box26365_3_gram29_run0 := by decide +kernel

private theorem box26365_3_gram29_run : box26365_3_gram25_right.bind (run row26365Orientation.signs 9 0x942090429240907270967692609290729642) = box26365_3_gram29_run0 :=
  box26365_3_gram29_run0_eq

def box26365_3_gram29 : Tree 12 := .close 9 0x942090429240907270967692609290729642
private theorem box26365_3_gram29_checked : box26365_3_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram29_run (by decide +kernel)

def box26365_3_gram25 : Tree 12 := .split 1 0x7042 2 9 (-146378951263245) box26365_3_gram26 box26365_3_gram29
private theorem box26365_3_gram25_checked : box26365_3_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram25_run box26365_3_gram25_left_eq box26365_3_gram25_right_eq box26365_3_gram26_checked box26365_3_gram29_checked

def box26365_3_gram23 : Tree 12 := .split 41 0xa297a186a16565a1a261a951a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a186a16565a1a261a821a16565a1a186a821a297a165529374929132 2 4 (-129540525510111) box26365_3_gram24 box26365_3_gram25
private theorem box26365_3_gram23_checked : box26365_3_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram23_run box26365_3_gram23_left_eq box26365_3_gram23_right_eq box26365_3_gram24_checked box26365_3_gram25_checked

private def box26365_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram22_right.bind (run row26365Orientation.signs 23 0xa186a16565a1a821a16565a1a251a186a8219140a165529390723290709690419130907270967692609296429042))).map Grid.toRows)
private def box26365_3_gram30_run0 : Option (Grid 12) := box26365_3_gram30_run0Rows.map Grid.ofRows
private theorem box26365_3_gram30_run0_eq : (box26365_3_gram22_right.bind (run row26365Orientation.signs 23 0xa186a16565a1a821a16565a1a251a186a8219140a165529390723290709690419130907270967692609296429042)) = box26365_3_gram30_run0 := by decide +kernel

private theorem box26365_3_gram30_run : box26365_3_gram22_right.bind (run row26365Orientation.signs 23 0xa186a16565a1a821a16565a1a251a186a8219140a165529390723290709690419130907270967692609296429042) = box26365_3_gram30_run0 :=
  box26365_3_gram30_run0_eq

private def box26365_3_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram30_run0 0 0 2 4 (-129540525510111) false).map Grid.toRows)
private def box26365_3_gram30_left : Option (Grid 12) := box26365_3_gram30_leftRows.map Grid.ofRows
private theorem box26365_3_gram30_left_eq : splitChild? row26365Orientation.signs box26365_3_gram30_run0 0 0 2 4 (-129540525510111) false = box26365_3_gram30_left := by decide +kernel

private def box26365_3_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_3_gram30_run0 0 0 2 4 (-129540525510111) true).map Grid.toRows)
private def box26365_3_gram30_right : Option (Grid 12) := box26365_3_gram30_rightRows.map Grid.ofRows
private theorem box26365_3_gram30_right_eq : splitChild? row26365Orientation.signs box26365_3_gram30_run0 0 0 2 4 (-129540525510111) true = box26365_3_gram30_right := by decide +kernel

private def box26365_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram30_left.bind (run row26365Orientation.signs 12 0x86a1a861a82181a6a186a195a9629642a951a251a8212140))).map Grid.toRows)
private def box26365_3_gram31_run0 : Option (Grid 12) := box26365_3_gram31_run0Rows.map Grid.ofRows
private theorem box26365_3_gram31_run0_eq : (box26365_3_gram30_left.bind (run row26365Orientation.signs 12 0x86a1a861a82181a6a186a195a9629642a951a251a8212140)) = box26365_3_gram31_run0 := by decide +kernel

private theorem box26365_3_gram31_run : box26365_3_gram30_left.bind (run row26365Orientation.signs 12 0x86a1a861a82181a6a186a195a9629642a951a251a8212140) = box26365_3_gram31_run0 :=
  box26365_3_gram31_run0_eq

def box26365_3_gram31 : Tree 12 := .close 12 0x86a1a861a82181a6a186a195a9629642a951a251a8212140
private theorem box26365_3_gram31_checked : box26365_3_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_3_gram31_run (by decide +kernel)

private def box26365_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_3_gram30_right.bind (run row26365Orientation.signs 24 0xa794a953a742a251a3215321214032104297a386a3762194736452933290634091407420631074927092609296429042))).map Grid.toRows)
private def box26365_3_gram32_run0 : Option (Grid 12) := box26365_3_gram32_run0Rows.map Grid.ofRows
private theorem box26365_3_gram32_run0_eq : (box26365_3_gram30_right.bind (run row26365Orientation.signs 24 0xa794a953a742a251a3215321214032104297a386a3762194736452933290634091407420631074927092609296429042)) = box26365_3_gram32_run0 := by decide +kernel

private theorem box26365_3_gram32_run : box26365_3_gram30_right.bind (run row26365Orientation.signs 24 0xa794a953a742a251a3215321214032104297a386a3762194736452933290634091407420631074927092609296429042) = box26365_3_gram32_run0 :=
  box26365_3_gram32_run0_eq

def box26365_3_gram32 : Tree 12 := .close 24 0xa794a953a742a251a3215321214032104297a386a3762194736452933290634091407420631074927092609296429042
private theorem box26365_3_gram32_checked : box26365_3_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram30_right = true :=
  Tree.checkToFrom_close_eq box26365_3_gram32_run (by decide +kernel)

def box26365_3_gram30 : Tree 12 := .split 23 0xa186a16565a1a821a16565a1a251a186a8219140a165529390723290709690419130907270967692609296429042 2 4 (-129540525510111) box26365_3_gram31 box26365_3_gram32
private theorem box26365_3_gram30_checked : box26365_3_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram30_run box26365_3_gram30_left_eq box26365_3_gram30_right_eq box26365_3_gram31_checked box26365_3_gram32_checked

def box26365_3_gram22 : Tree 12 := .split 0 0x0 2 9 (-134601616162645) box26365_3_gram23 box26365_3_gram30
private theorem box26365_3_gram22_checked : box26365_3_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram22_run box26365_3_gram22_left_eq box26365_3_gram22_right_eq box26365_3_gram23_checked box26365_3_gram30_checked

def box26365_3_gram20 : Tree 12 := .split 0 0x0 2 4 (-148481922023990) box26365_3_gram21 box26365_3_gram22
private theorem box26365_3_gram20_checked : box26365_3_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_3_gram20_run box26365_3_gram20_left_eq box26365_3_gram20_right_eq box26365_3_gram21_checked box26365_3_gram22_checked

def box26365_3_gram2 : Tree 12 := .split 2 0x32402140 2 9 (-158156286363845) box26365_3_gram3 box26365_3_gram20
theorem box26365_3_gram2_checked : box26365_3_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_3_gram2_run box26365_3_gram2_left_eq box26365_3_gram2_right_eq box26365_3_gram3_checked box26365_3_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
