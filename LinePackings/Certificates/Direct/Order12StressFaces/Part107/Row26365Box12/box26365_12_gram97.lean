module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box12.Bounds

/-! # Gram checks for row 26365 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram1_right.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_12_gram97_run0 : Option (Grid 12) := box26365_12_gram97_run0Rows.map Grid.ofRows
private theorem box26365_12_gram97_run0_eq : (box26365_12_gram1_right.bind (run row26365Orientation.signs 1 0x8462)) = box26365_12_gram97_run0 := by decide +kernel

private theorem box26365_12_gram97_run : box26365_12_gram1_right.bind (run row26365Orientation.signs 1 0x8462) = box26365_12_gram97_run0 :=
  box26365_12_gram97_run0_eq

private def box26365_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram97_run0 0 0 2 9 (-163089952817595) false).map Grid.toRows)
private def box26365_12_gram97_left : Option (Grid 12) := box26365_12_gram97_leftRows.map Grid.ofRows
private theorem box26365_12_gram97_left_eq : splitChild? row26365Orientation.signs box26365_12_gram97_run0 0 0 2 9 (-163089952817595) false = box26365_12_gram97_left := by decide +kernel

private def box26365_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram97_run0 0 0 2 9 (-163089952817595) true).map Grid.toRows)
private def box26365_12_gram97_right : Option (Grid 12) := box26365_12_gram97_rightRows.map Grid.ofRows
private theorem box26365_12_gram97_right_eq : splitChild? row26365Orientation.signs box26365_12_gram97_run0 0 0 2 9 (-163089952817595) true = box26365_12_gram97_right := by decide +kernel

private theorem box26365_12_gram98_run : box26365_12_gram97_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram97_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram97_left

private def box26365_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram97_left 0 0 2 4 (-69039356163708) false).map Grid.toRows)
private def box26365_12_gram98_left : Option (Grid 12) := box26365_12_gram98_leftRows.map Grid.ofRows
private theorem box26365_12_gram98_left_eq : splitChild? row26365Orientation.signs box26365_12_gram97_left 0 0 2 4 (-69039356163708) false = box26365_12_gram98_left := by decide +kernel

private def box26365_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram97_left 0 0 2 4 (-69039356163708) true).map Grid.toRows)
private def box26365_12_gram98_right : Option (Grid 12) := box26365_12_gram98_rightRows.map Grid.ofRows
private theorem box26365_12_gram98_right_eq : splitChild? row26365Orientation.signs box26365_12_gram97_left 0 0 2 4 (-69039356163708) true = box26365_12_gram98_right := by decide +kernel

private def box26365_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram98_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_12_gram99_run0 : Option (Grid 12) := box26365_12_gram99_run0Rows.map Grid.ofRows
private theorem box26365_12_gram99_run0_eq : (box26365_12_gram98_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_12_gram99_run0 := by decide +kernel

private theorem box26365_12_gram99_run : box26365_12_gram98_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_12_gram99_run0 :=
  box26365_12_gram99_run0_eq

private def box26365_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram99_run0 0 0 2 9 (-185840251373118) false).map Grid.toRows)
private def box26365_12_gram99_left : Option (Grid 12) := box26365_12_gram99_leftRows.map Grid.ofRows
private theorem box26365_12_gram99_left_eq : splitChild? row26365Orientation.signs box26365_12_gram99_run0 0 0 2 9 (-185840251373118) false = box26365_12_gram99_left := by decide +kernel

private def box26365_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram99_run0 0 0 2 9 (-185840251373118) true).map Grid.toRows)
private def box26365_12_gram99_right : Option (Grid 12) := box26365_12_gram99_rightRows.map Grid.ofRows
private theorem box26365_12_gram99_right_eq : splitChild? row26365Orientation.signs box26365_12_gram99_run0 0 0 2 9 (-185840251373118) true = box26365_12_gram99_right := by decide +kernel

private theorem box26365_12_gram100_run : box26365_12_gram99_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram99_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram99_left

private def box26365_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram99_left 0 0 2 4 (-88232725492678) false).map Grid.toRows)
private def box26365_12_gram100_left : Option (Grid 12) := box26365_12_gram100_leftRows.map Grid.ofRows
private theorem box26365_12_gram100_left_eq : splitChild? row26365Orientation.signs box26365_12_gram99_left 0 0 2 4 (-88232725492678) false = box26365_12_gram100_left := by decide +kernel

private def box26365_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram99_left 0 0 2 4 (-88232725492678) true).map Grid.toRows)
private def box26365_12_gram100_right : Option (Grid 12) := box26365_12_gram100_rightRows.map Grid.ofRows
private theorem box26365_12_gram100_right_eq : splitChild? row26365Orientation.signs box26365_12_gram99_left 0 0 2 4 (-88232725492678) true = box26365_12_gram100_right := by decide +kernel

private def box26365_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram100_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_12_gram101_run0 : Option (Grid 12) := box26365_12_gram101_run0Rows.map Grid.ofRows
private theorem box26365_12_gram101_run0_eq : (box26365_12_gram100_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_12_gram101_run0 := by decide +kernel

private theorem box26365_12_gram101_run : box26365_12_gram100_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_12_gram101_run0 :=
  box26365_12_gram101_run0_eq

private def box26365_12_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram101_run0 0 0 2 9 (-197215400650879) false).map Grid.toRows)
private def box26365_12_gram101_left : Option (Grid 12) := box26365_12_gram101_leftRows.map Grid.ofRows
private theorem box26365_12_gram101_left_eq : splitChild? row26365Orientation.signs box26365_12_gram101_run0 0 0 2 9 (-197215400650879) false = box26365_12_gram101_left := by decide +kernel

private def box26365_12_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram101_run0 0 0 2 9 (-197215400650879) true).map Grid.toRows)
private def box26365_12_gram101_right : Option (Grid 12) := box26365_12_gram101_rightRows.map Grid.ofRows
private theorem box26365_12_gram101_right_eq : splitChild? row26365Orientation.signs box26365_12_gram101_run0 0 0 2 9 (-197215400650879) true = box26365_12_gram101_right := by decide +kernel

private def box26365_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram101_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293b483b0826142804263813241a8218521542153218740824021408720b28721948043846087406340914090426042806191659072607270425293769274929642))).map Grid.toRows)
private def box26365_12_gram102_run0 : Option (Grid 12) := box26365_12_gram102_run0Rows.map Grid.ofRows
private theorem box26365_12_gram102_run0_eq : (box26365_12_gram101_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293b483b0826142804263813241a8218521542153218740824021408720b28721948043846087406340914090426042806191659072607270425293769274929642)) = box26365_12_gram102_run0 := by decide +kernel

private def box26365_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram102_run0.bind (run row26365Orientation.signs 16 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293))).map Grid.toRows)
private def box26365_12_gram102_run32 : Option (Grid 12) := box26365_12_gram102_run32Rows.map Grid.ofRows
private theorem box26365_12_gram102_run32_eq : (box26365_12_gram102_run0.bind (run row26365Orientation.signs 16 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293)) = box26365_12_gram102_run32 := by decide +kernel

private theorem box26365_12_gram102_run : box26365_12_gram101_left.bind (run row26365Orientation.signs 48 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293b483b0826142804263813241a8218521542153218740824021408720b28721948043846087406340914090426042806191659072607270425293769274929642) = box26365_12_gram102_run32 :=
  run_from_eq row26365Orientation.signs 32 16 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293b483b0826142804263813241a8218521542153218740824021408720b28721948043846087406340914090426042806191659072607270425293769274929642 box26365_12_gram102_run0_eq (box26365_12_gram102_run32_eq)

def box26365_12_gram102 : Tree 12 := .close 48 0x21b8b297b1a5b582b972b542b980b480984082408420b28785a6a18665935293b483b0826142804263813241a8218521542153218740824021408720b28721948043846087406340914090426042806191659072607270425293769274929642
private theorem box26365_12_gram102_checked : box26365_12_gram102.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram101_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram102_run (by decide +kernel)

private def box26365_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram101_right.bind (run row26365Orientation.signs 32 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b0829082906280428261526180613241a82187218460874021406310b287a1652174986465938043604287617621846063407140713073206194607471427042916573646593769274929642))).map Grid.toRows)
private def box26365_12_gram103_run0 : Option (Grid 12) := box26365_12_gram103_run0Rows.map Grid.ofRows
private theorem box26365_12_gram103_run0_eq : (box26365_12_gram101_right.bind (run row26365Orientation.signs 32 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b0829082906280428261526180613241a82187218460874021406310b287a1652174986465938043604287617621846063407140713073206194607471427042916573646593769274929642)) = box26365_12_gram103_run0 := by decide +kernel

private def box26365_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram103_run0.bind (run row26365Orientation.signs 32 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b08290829062804282615261))).map Grid.toRows)
private def box26365_12_gram103_run32 : Option (Grid 12) := box26365_12_gram103_run32Rows.map Grid.ofRows
private theorem box26365_12_gram103_run32_eq : (box26365_12_gram103_run0.bind (run row26365Orientation.signs 32 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b08290829062804282615261)) = box26365_12_gram103_run32 := by decide +kernel

private def box26365_12_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram103_run32.bind (run row26365Orientation.signs 4 0xb472b281b4802130))).map Grid.toRows)
private def box26365_12_gram103_run64 : Option (Grid 12) := box26365_12_gram103_run64Rows.map Grid.ofRows
private theorem box26365_12_gram103_run64_eq : (box26365_12_gram103_run32.bind (run row26365Orientation.signs 4 0xb472b281b4802130)) = box26365_12_gram103_run64 := by decide +kernel

private theorem box26365_12_gram103_run : box26365_12_gram101_right.bind (run row26365Orientation.signs 68 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b0829082906280428261526180613241a82187218460874021406310b287a1652174986465938043604287617621846063407140713073206194607471427042916573646593769274929642) = box26365_12_gram103_run64 :=
  run_from_eq row26365Orientation.signs 32 36 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b0829082906280428261526180613241a82187218460874021406310b287a1652174986465938043604287617621846063407140713073206194607471427042916573646593769274929642 box26365_12_gram103_run0_eq (run_from_eq row26365Orientation.signs 32 4 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b08290829062804282615261 box26365_12_gram103_run32_eq (box26365_12_gram103_run64_eq))

def box26365_12_gram103 : Tree 12 := .close 68 0xb472b281b48021308420b297b1a5a165b1a4b0746593b482b082b972b54281325421b980b48098408240324084203210b287a1865293b4838143b382b0829082906280428261526180613241a82187218460874021406310b287a1652174986465938043604287617621846063407140713073206194607471427042916573646593769274929642
private theorem box26365_12_gram103_checked : box26365_12_gram103.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram101_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram103_run (by decide +kernel)

def box26365_12_gram101 : Tree 12 := .split 1 0x3240 2 9 (-197215400650879) box26365_12_gram102 box26365_12_gram103
private theorem box26365_12_gram101_checked : box26365_12_gram101.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram100_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram101_run box26365_12_gram101_left_eq box26365_12_gram101_right_eq box26365_12_gram102_checked box26365_12_gram103_checked

private def box26365_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram100_right.bind (run row26365Orientation.signs 11 0x82418240214084302194804291656593804384629642))).map Grid.toRows)
private def box26365_12_gram104_run0 : Option (Grid 12) := box26365_12_gram104_run0Rows.map Grid.ofRows
private theorem box26365_12_gram104_run0_eq : (box26365_12_gram100_right.bind (run row26365Orientation.signs 11 0x82418240214084302194804291656593804384629642)) = box26365_12_gram104_run0 := by decide +kernel

private theorem box26365_12_gram104_run : box26365_12_gram100_right.bind (run row26365Orientation.signs 11 0x82418240214084302194804291656593804384629642) = box26365_12_gram104_run0 :=
  box26365_12_gram104_run0_eq

def box26365_12_gram104 : Tree 12 := .close 11 0x82418240214084302194804291656593804384629642
private theorem box26365_12_gram104_checked : box26365_12_gram104.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram104_run (by decide +kernel)

def box26365_12_gram100 : Tree 12 := .split 0 0x0 2 4 (-88232725492678) box26365_12_gram101 box26365_12_gram104
private theorem box26365_12_gram100_checked : box26365_12_gram100.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram100_run box26365_12_gram100_left_eq box26365_12_gram100_right_eq box26365_12_gram101_checked box26365_12_gram104_checked

private def box26365_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram99_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_12_gram105_run0 : Option (Grid 12) := box26365_12_gram105_run0Rows.map Grid.ofRows
private theorem box26365_12_gram105_run0_eq : (box26365_12_gram99_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_12_gram105_run0 := by decide +kernel

private theorem box26365_12_gram105_run : box26365_12_gram99_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_12_gram105_run0 :=
  box26365_12_gram105_run0_eq

private def box26365_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram105_run0 0 0 2 4 (-88232725492678) false).map Grid.toRows)
private def box26365_12_gram105_left : Option (Grid 12) := box26365_12_gram105_leftRows.map Grid.ofRows
private theorem box26365_12_gram105_left_eq : splitChild? row26365Orientation.signs box26365_12_gram105_run0 0 0 2 4 (-88232725492678) false = box26365_12_gram105_left := by decide +kernel

private def box26365_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram105_run0 0 0 2 4 (-88232725492678) true).map Grid.toRows)
private def box26365_12_gram105_right : Option (Grid 12) := box26365_12_gram105_rightRows.map Grid.ofRows
private theorem box26365_12_gram105_right_eq : splitChild? row26365Orientation.signs box26365_12_gram105_run0 0 0 2 4 (-88232725492678) true = box26365_12_gram105_right := by decide +kernel

private def box26365_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram105_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26365_12_gram106_run0 : Option (Grid 12) := box26365_12_gram106_run0Rows.map Grid.ofRows
private theorem box26365_12_gram106_run0_eq : (box26365_12_gram105_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_12_gram106_run0 := by decide +kernel

private theorem box26365_12_gram106_run : box26365_12_gram105_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_12_gram106_run0 :=
  box26365_12_gram106_run0_eq

private def box26365_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram106_run0 0 0 2 9 (-174465102095357) false).map Grid.toRows)
private def box26365_12_gram106_left : Option (Grid 12) := box26365_12_gram106_leftRows.map Grid.ofRows
private theorem box26365_12_gram106_left_eq : splitChild? row26365Orientation.signs box26365_12_gram106_run0 0 0 2 9 (-174465102095357) false = box26365_12_gram106_left := by decide +kernel

private def box26365_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram106_run0 0 0 2 9 (-174465102095357) true).map Grid.toRows)
private def box26365_12_gram106_right : Option (Grid 12) := box26365_12_gram106_rightRows.map Grid.ofRows
private theorem box26365_12_gram106_right_eq : splitChild? row26365Orientation.signs box26365_12_gram106_run0 0 0 2 9 (-174465102095357) true = box26365_12_gram106_right := by decide +kernel

private def box26365_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram106_left.bind (run row26365Orientation.signs 32 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a82187218460874093402140b287a16561942194876465938043904260426381876190417621846063409140714091307120a2976094907271427042769274929642))).map Grid.toRows)
private def box26365_12_gram107_run0 : Option (Grid 12) := box26365_12_gram107_run0Rows.map Grid.ofRows
private theorem box26365_12_gram107_run0_eq : (box26365_12_gram106_left.bind (run row26365Orientation.signs 32 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a82187218460874093402140b287a16561942194876465938043904260426381876190417621846063409140714091307120a2976094907271427042769274929642)) = box26365_12_gram107_run0 := by decide +kernel

private def box26365_12_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram107_run0.bind (run row26365Orientation.signs 31 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a821))).map Grid.toRows)
private def box26365_12_gram107_run32 : Option (Grid 12) := box26365_12_gram107_run32Rows.map Grid.ofRows
private theorem box26365_12_gram107_run32_eq : (box26365_12_gram107_run0.bind (run row26365Orientation.signs 31 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a821)) = box26365_12_gram107_run32 := by decide +kernel

private theorem box26365_12_gram107_run : box26365_12_gram106_left.bind (run row26365Orientation.signs 63 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a82187218460874093402140b287a16561942194876465938043904260426381876190417621846063409140714091307120a2976094907271427042769274929642) = box26365_12_gram107_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a82187218460874093402140b287a16561942194876465938043904260426381876190417621846063409140714091307120a2976094907271427042769274929642 box26365_12_gram107_run0_eq (box26365_12_gram107_run32_eq)

def box26365_12_gram107 : Tree 12 := .close 63 0xb472b281b4802130b297b1a5b074b482b082b972b5425421b980b48098408240324084203210b287a1865293b4838143b08280428261526180613241a82187218460874093402140b287a16561942194876465938043904260426381876190417621846063409140714091307120a2976094907271427042769274929642
private theorem box26365_12_gram107_checked : box26365_12_gram107.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram106_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram107_run (by decide +kernel)

private def box26365_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram106_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a1826180613241a8218721846093402140b287a186a165619421946593a8429042604287619041762193406340914071409130712090726072764271427042a29774929642))).map Grid.toRows)
private def box26365_12_gram108_run0 : Option (Grid 12) := box26365_12_gram108_run0Rows.map Grid.ofRows
private theorem box26365_12_gram108_run0_eq : (box26365_12_gram106_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a1826180613241a8218721846093402140b287a186a165619421946593a8429042604287619041762193406340914071409130712090726072764271427042a29774929642)) = box26365_12_gram108_run0 := by decide +kernel

private def box26365_12_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram108_run0.bind (run row26365Orientation.signs 24 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a182618061))).map Grid.toRows)
private def box26365_12_gram108_run32 : Option (Grid 12) := box26365_12_gram108_run32Rows.map Grid.ofRows
private theorem box26365_12_gram108_run32_eq : (box26365_12_gram108_run0.bind (run row26365Orientation.signs 24 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a182618061)) = box26365_12_gram108_run32 := by decide +kernel

private theorem box26365_12_gram108_run : box26365_12_gram106_right.bind (run row26365Orientation.signs 56 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a1826180613241a8218721846093402140b287a186a165619421946593a8429042604287619041762193406340914071409130712090726072764271427042a29774929642) = box26365_12_gram108_run32 :=
  run_from_eq row26365Orientation.signs 32 24 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a1826180613241a8218721846093402140b287a186a165619421946593a8429042604287619041762193406340914071409130712090726072764271427042a29774929642 box26365_12_gram108_run0_eq (box26365_12_gram108_run32_eq)

def box26365_12_gram108 : Tree 12 := .close 56 0x21b8b297b1a5b54252a1a2615421b980b48098408240b287a186a16598645293b4838143b382b082804265a1826180613241a8218721846093402140b287a186a165619421946593a8429042604287619041762193406340914071409130712090726072764271427042a29774929642
private theorem box26365_12_gram108_checked : box26365_12_gram108.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram106_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram108_run (by decide +kernel)

def box26365_12_gram106 : Tree 12 := .split 2 0x32402140 2 9 (-174465102095357) box26365_12_gram107 box26365_12_gram108
private theorem box26365_12_gram106_checked : box26365_12_gram106.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram106_run box26365_12_gram106_left_eq box26365_12_gram106_right_eq box26365_12_gram107_checked box26365_12_gram108_checked

private def box26365_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram105_right.bind (run row26365Orientation.signs 19 0x9083904280429870847098408740872098648043749270829072846270629642764280427042))).map Grid.toRows)
private def box26365_12_gram109_run0 : Option (Grid 12) := box26365_12_gram109_run0Rows.map Grid.ofRows
private theorem box26365_12_gram109_run0_eq : (box26365_12_gram105_right.bind (run row26365Orientation.signs 19 0x9083904280429870847098408740872098648043749270829072846270629642764280427042)) = box26365_12_gram109_run0 := by decide +kernel

private theorem box26365_12_gram109_run : box26365_12_gram105_right.bind (run row26365Orientation.signs 19 0x9083904280429870847098408740872098648043749270829072846270629642764280427042) = box26365_12_gram109_run0 :=
  box26365_12_gram109_run0_eq

def box26365_12_gram109 : Tree 12 := .close 19 0x9083904280429870847098408740872098648043749270829072846270629642764280427042
private theorem box26365_12_gram109_checked : box26365_12_gram109.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram109_run (by decide +kernel)

def box26365_12_gram105 : Tree 12 := .split 1 0x7492 2 4 (-88232725492678) box26365_12_gram106 box26365_12_gram109
private theorem box26365_12_gram105_checked : box26365_12_gram105.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram99_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram105_run box26365_12_gram105_left_eq box26365_12_gram105_right_eq box26365_12_gram106_checked box26365_12_gram109_checked

def box26365_12_gram99 : Tree 12 := .split 1 0x8462 2 9 (-185840251373118) box26365_12_gram100 box26365_12_gram105
private theorem box26365_12_gram99_checked : box26365_12_gram99.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram99_run box26365_12_gram99_left_eq box26365_12_gram99_right_eq box26365_12_gram100_checked box26365_12_gram105_checked

private def box26365_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram98_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_12_gram110_run0 : Option (Grid 12) := box26365_12_gram110_run0Rows.map Grid.ofRows
private theorem box26365_12_gram110_run0_eq : (box26365_12_gram98_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_12_gram110_run0 := by decide +kernel

private theorem box26365_12_gram110_run : box26365_12_gram98_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_12_gram110_run0 :=
  box26365_12_gram110_run0_eq

def box26365_12_gram110 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_12_gram110_checked : box26365_12_gram110.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram110_run (by decide +kernel)

def box26365_12_gram98 : Tree 12 := .split 0 0x0 2 4 (-69039356163708) box26365_12_gram99 box26365_12_gram110
private theorem box26365_12_gram98_checked : box26365_12_gram98.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram98_run box26365_12_gram98_left_eq box26365_12_gram98_right_eq box26365_12_gram99_checked box26365_12_gram110_checked

private theorem box26365_12_gram111_run : box26365_12_gram97_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram97_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram97_right

private def box26365_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram97_right 0 0 2 4 (-69039356163708) false).map Grid.toRows)
private def box26365_12_gram111_left : Option (Grid 12) := box26365_12_gram111_leftRows.map Grid.ofRows
private theorem box26365_12_gram111_left_eq : splitChild? row26365Orientation.signs box26365_12_gram97_right 0 0 2 4 (-69039356163708) false = box26365_12_gram111_left := by decide +kernel

private def box26365_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram97_right 0 0 2 4 (-69039356163708) true).map Grid.toRows)
private def box26365_12_gram111_right : Option (Grid 12) := box26365_12_gram111_rightRows.map Grid.ofRows
private theorem box26365_12_gram111_right_eq : splitChild? row26365Orientation.signs box26365_12_gram97_right 0 0 2 4 (-69039356163708) true = box26365_12_gram111_right := by decide +kernel

private theorem box26365_12_gram112_run : box26365_12_gram111_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram111_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram111_left

private def box26365_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram111_left 0 0 2 9 (-140339654262072) false).map Grid.toRows)
private def box26365_12_gram112_left : Option (Grid 12) := box26365_12_gram112_leftRows.map Grid.ofRows
private theorem box26365_12_gram112_left_eq : splitChild? row26365Orientation.signs box26365_12_gram111_left 0 0 2 9 (-140339654262072) false = box26365_12_gram112_left := by decide +kernel

private def box26365_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram111_left 0 0 2 9 (-140339654262072) true).map Grid.toRows)
private def box26365_12_gram112_right : Option (Grid 12) := box26365_12_gram112_rightRows.map Grid.ofRows
private theorem box26365_12_gram112_right_eq : splitChild? row26365Orientation.signs box26365_12_gram111_left 0 0 2 9 (-140339654262072) true = box26365_12_gram112_right := by decide +kernel

private def box26365_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram112_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_12_gram113_run0 : Option (Grid 12) := box26365_12_gram113_run0Rows.map Grid.ofRows
private theorem box26365_12_gram113_run0_eq : (box26365_12_gram112_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_12_gram113_run0 := by decide +kernel

private theorem box26365_12_gram113_run : box26365_12_gram112_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_12_gram113_run0 :=
  box26365_12_gram113_run0_eq

private def box26365_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram113_run0 0 0 2 4 (-88232725492678) false).map Grid.toRows)
private def box26365_12_gram113_left : Option (Grid 12) := box26365_12_gram113_leftRows.map Grid.ofRows
private theorem box26365_12_gram113_left_eq : splitChild? row26365Orientation.signs box26365_12_gram113_run0 0 0 2 4 (-88232725492678) false = box26365_12_gram113_left := by decide +kernel

private def box26365_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram113_run0 0 0 2 4 (-88232725492678) true).map Grid.toRows)
private def box26365_12_gram113_right : Option (Grid 12) := box26365_12_gram113_rightRows.map Grid.ofRows
private theorem box26365_12_gram113_right_eq : splitChild? row26365Orientation.signs box26365_12_gram113_run0 0 0 2 4 (-88232725492678) true = box26365_12_gram113_right := by decide +kernel

private theorem box26365_12_gram114_run : box26365_12_gram113_left.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram113_left :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram113_left

private def box26365_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram113_left 0 0 2 9 (-151714803539834) false).map Grid.toRows)
private def box26365_12_gram114_left : Option (Grid 12) := box26365_12_gram114_leftRows.map Grid.ofRows
private theorem box26365_12_gram114_left_eq : splitChild? row26365Orientation.signs box26365_12_gram113_left 0 0 2 9 (-151714803539834) false = box26365_12_gram114_left := by decide +kernel

private def box26365_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram113_left 0 0 2 9 (-151714803539834) true).map Grid.toRows)
private def box26365_12_gram114_right : Option (Grid 12) := box26365_12_gram114_rightRows.map Grid.ofRows
private theorem box26365_12_gram114_right_eq : splitChild? row26365Orientation.signs box26365_12_gram113_left 0 0 2 9 (-151714803539834) true = box26365_12_gram114_right := by decide +kernel

private def box26365_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram114_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_12_gram115_run0 : Option (Grid 12) := box26365_12_gram115_run0Rows.map Grid.ofRows
private theorem box26365_12_gram115_run0_eq : (box26365_12_gram114_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_12_gram115_run0 := by decide +kernel

private theorem box26365_12_gram115_run : box26365_12_gram114_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_12_gram115_run0 :=
  box26365_12_gram115_run0_eq

private def box26365_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram115_run0 0 0 2 4 (-97829410157163) false).map Grid.toRows)
private def box26365_12_gram115_left : Option (Grid 12) := box26365_12_gram115_leftRows.map Grid.ofRows
private theorem box26365_12_gram115_left_eq : splitChild? row26365Orientation.signs box26365_12_gram115_run0 0 0 2 4 (-97829410157163) false = box26365_12_gram115_left := by decide +kernel

private def box26365_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram115_run0 0 0 2 4 (-97829410157163) true).map Grid.toRows)
private def box26365_12_gram115_right : Option (Grid 12) := box26365_12_gram115_rightRows.map Grid.ofRows
private theorem box26365_12_gram115_right_eq : splitChild? row26365Orientation.signs box26365_12_gram115_run0 0 0 2 4 (-97829410157163) true = box26365_12_gram115_right := by decide +kernel

private def box26365_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram115_left.bind (run row26365Orientation.signs 25 0x21a661a5a16565a1a25165212140a186a1656194219465935293a8429340634091409130a2976094a2649072964270423240))).map Grid.toRows)
private def box26365_12_gram116_run0 : Option (Grid 12) := box26365_12_gram116_run0Rows.map Grid.ofRows
private theorem box26365_12_gram116_run0_eq : (box26365_12_gram115_left.bind (run row26365Orientation.signs 25 0x21a661a5a16565a1a25165212140a186a1656194219465935293a8429340634091409130a2976094a2649072964270423240)) = box26365_12_gram116_run0 := by decide +kernel

private theorem box26365_12_gram116_run : box26365_12_gram115_left.bind (run row26365Orientation.signs 25 0x21a661a5a16565a1a25165212140a186a1656194219465935293a8429340634091409130a2976094a2649072964270423240) = box26365_12_gram116_run0 :=
  box26365_12_gram116_run0_eq

def box26365_12_gram116 : Tree 12 := .close 25 0x21a661a5a16565a1a25165212140a186a1656194219465935293a8429340634091409130a2976094a2649072964270423240
private theorem box26365_12_gram116_checked : box26365_12_gram116.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram115_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram116_run (by decide +kernel)

private def box26365_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram115_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_12_gram117_run0 : Option (Grid 12) := box26365_12_gram117_run0Rows.map Grid.ofRows
private theorem box26365_12_gram117_run0_eq : (box26365_12_gram115_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_12_gram117_run0 := by decide +kernel

private theorem box26365_12_gram117_run : box26365_12_gram115_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_12_gram117_run0 :=
  box26365_12_gram117_run0_eq

def box26365_12_gram117 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_12_gram117_checked : box26365_12_gram117.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram115_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram117_run (by decide +kernel)

def box26365_12_gram115 : Tree 12 := .split 3 0x907270427492 2 4 (-97829410157163) box26365_12_gram116 box26365_12_gram117
private theorem box26365_12_gram115_checked : box26365_12_gram115.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram114_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram115_run box26365_12_gram115_left_eq box26365_12_gram115_right_eq box26365_12_gram116_checked box26365_12_gram117_checked

private def box26365_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram114_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_12_gram118_run0 : Option (Grid 12) := box26365_12_gram118_run0Rows.map Grid.ofRows
private theorem box26365_12_gram118_run0_eq : (box26365_12_gram114_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_12_gram118_run0 := by decide +kernel

private theorem box26365_12_gram118_run : box26365_12_gram114_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_12_gram118_run0 :=
  box26365_12_gram118_run0_eq

private def box26365_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram118_run0 0 0 2 4 (-97829410157163) false).map Grid.toRows)
private def box26365_12_gram118_left : Option (Grid 12) := box26365_12_gram118_leftRows.map Grid.ofRows
private theorem box26365_12_gram118_left_eq : splitChild? row26365Orientation.signs box26365_12_gram118_run0 0 0 2 4 (-97829410157163) false = box26365_12_gram118_left := by decide +kernel

private def box26365_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram118_run0 0 0 2 4 (-97829410157163) true).map Grid.toRows)
private def box26365_12_gram118_right : Option (Grid 12) := box26365_12_gram118_rightRows.map Grid.ofRows
private theorem box26365_12_gram118_right_eq : splitChild? row26365Orientation.signs box26365_12_gram118_run0 0 0 2 4 (-97829410157163) true = box26365_12_gram118_right := by decide +kernel

private def box26365_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram118_left.bind (run row26365Orientation.signs 3 0x942090727042))).map Grid.toRows)
private def box26365_12_gram119_run0 : Option (Grid 12) := box26365_12_gram119_run0Rows.map Grid.ofRows
private theorem box26365_12_gram119_run0_eq : (box26365_12_gram118_left.bind (run row26365Orientation.signs 3 0x942090727042)) = box26365_12_gram119_run0 := by decide +kernel

private theorem box26365_12_gram119_run : box26365_12_gram118_left.bind (run row26365Orientation.signs 3 0x942090727042) = box26365_12_gram119_run0 :=
  box26365_12_gram119_run0_eq

def box26365_12_gram119 : Tree 12 := .close 3 0x942090727042
private theorem box26365_12_gram119_checked : box26365_12_gram119.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram118_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram119_run (by decide +kernel)

private def box26365_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram118_right.bind (run row26365Orientation.signs 7 0x7064769270926092907296427042))).map Grid.toRows)
private def box26365_12_gram120_run0 : Option (Grid 12) := box26365_12_gram120_run0Rows.map Grid.ofRows
private theorem box26365_12_gram120_run0_eq : (box26365_12_gram118_right.bind (run row26365Orientation.signs 7 0x7064769270926092907296427042)) = box26365_12_gram120_run0 := by decide +kernel

private theorem box26365_12_gram120_run : box26365_12_gram118_right.bind (run row26365Orientation.signs 7 0x7064769270926092907296427042) = box26365_12_gram120_run0 :=
  box26365_12_gram120_run0_eq

def box26365_12_gram120 : Tree 12 := .close 7 0x7064769270926092907296427042
private theorem box26365_12_gram120_checked : box26365_12_gram120.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram120_run (by decide +kernel)

def box26365_12_gram118 : Tree 12 := .split 1 0x7492 2 4 (-97829410157163) box26365_12_gram119 box26365_12_gram120
private theorem box26365_12_gram118_checked : box26365_12_gram118.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram114_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram118_run box26365_12_gram118_left_eq box26365_12_gram118_right_eq box26365_12_gram119_checked box26365_12_gram120_checked

def box26365_12_gram114 : Tree 12 := .split 0 0x0 2 9 (-151714803539834) box26365_12_gram115 box26365_12_gram118
private theorem box26365_12_gram114_checked : box26365_12_gram114.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram113_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram114_run box26365_12_gram114_left_eq box26365_12_gram114_right_eq box26365_12_gram115_checked box26365_12_gram118_checked

private def box26365_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram113_right.bind (run row26365Orientation.signs 16 0x9083904280429870847087408720986480439072846270629642764280427042))).map Grid.toRows)
private def box26365_12_gram121_run0 : Option (Grid 12) := box26365_12_gram121_run0Rows.map Grid.ofRows
private theorem box26365_12_gram121_run0_eq : (box26365_12_gram113_right.bind (run row26365Orientation.signs 16 0x9083904280429870847087408720986480439072846270629642764280427042)) = box26365_12_gram121_run0 := by decide +kernel

private theorem box26365_12_gram121_run : box26365_12_gram113_right.bind (run row26365Orientation.signs 16 0x9083904280429870847087408720986480439072846270629642764280427042) = box26365_12_gram121_run0 :=
  box26365_12_gram121_run0_eq

def box26365_12_gram121 : Tree 12 := .close 16 0x9083904280429870847087408720986480439072846270629642764280427042
private theorem box26365_12_gram121_checked : box26365_12_gram121.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram113_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram121_run (by decide +kernel)

def box26365_12_gram113 : Tree 12 := .split 1 0x7492 2 4 (-88232725492678) box26365_12_gram114 box26365_12_gram121
private theorem box26365_12_gram113_checked : box26365_12_gram113.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram113_run box26365_12_gram113_left_eq box26365_12_gram113_right_eq box26365_12_gram114_checked box26365_12_gram121_checked

private theorem box26365_12_gram122_run : box26365_12_gram112_right.bind (run row26365Orientation.signs 0 0x0) = box26365_12_gram112_right :=
  run_from_zero row26365Orientation.signs 0 box26365_12_gram112_right

private def box26365_12_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram112_right 0 0 2 4 (-88232725492678) false).map Grid.toRows)
private def box26365_12_gram122_left : Option (Grid 12) := box26365_12_gram122_leftRows.map Grid.ofRows
private theorem box26365_12_gram122_left_eq : splitChild? row26365Orientation.signs box26365_12_gram112_right 0 0 2 4 (-88232725492678) false = box26365_12_gram122_left := by decide +kernel

private def box26365_12_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram112_right 0 0 2 4 (-88232725492678) true).map Grid.toRows)
private def box26365_12_gram122_right : Option (Grid 12) := box26365_12_gram122_rightRows.map Grid.ofRows
private theorem box26365_12_gram122_right_eq : splitChild? row26365Orientation.signs box26365_12_gram112_right 0 0 2 4 (-88232725492678) true = box26365_12_gram122_right := by decide +kernel

private def box26365_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram122_left.bind (run row26365Orientation.signs 3 0x706276427492))).map Grid.toRows)
private def box26365_12_gram123_run0 : Option (Grid 12) := box26365_12_gram123_run0Rows.map Grid.ofRows
private theorem box26365_12_gram123_run0_eq : (box26365_12_gram122_left.bind (run row26365Orientation.signs 3 0x706276427492)) = box26365_12_gram123_run0 := by decide +kernel

private theorem box26365_12_gram123_run : box26365_12_gram122_left.bind (run row26365Orientation.signs 3 0x706276427492) = box26365_12_gram123_run0 :=
  box26365_12_gram123_run0_eq

private def box26365_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram123_run0 0 0 2 9 (-128964504984311) false).map Grid.toRows)
private def box26365_12_gram123_left : Option (Grid 12) := box26365_12_gram123_leftRows.map Grid.ofRows
private theorem box26365_12_gram123_left_eq : splitChild? row26365Orientation.signs box26365_12_gram123_run0 0 0 2 9 (-128964504984311) false = box26365_12_gram123_left := by decide +kernel

private def box26365_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_12_gram123_run0 0 0 2 9 (-128964504984311) true).map Grid.toRows)
private def box26365_12_gram123_right : Option (Grid 12) := box26365_12_gram123_rightRows.map Grid.ofRows
private theorem box26365_12_gram123_right_eq : splitChild? row26365Orientation.signs box26365_12_gram123_run0 0 0 2 9 (-128964504984311) true = box26365_12_gram123_right := by decide +kernel

private def box26365_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram123_left.bind (run row26365Orientation.signs 16 0x7420709290727064769274926092964292409072706476927492609290729642))).map Grid.toRows)
private def box26365_12_gram124_run0 : Option (Grid 12) := box26365_12_gram124_run0Rows.map Grid.ofRows
private theorem box26365_12_gram124_run0_eq : (box26365_12_gram123_left.bind (run row26365Orientation.signs 16 0x7420709290727064769274926092964292409072706476927492609290729642)) = box26365_12_gram124_run0 := by decide +kernel

private theorem box26365_12_gram124_run : box26365_12_gram123_left.bind (run row26365Orientation.signs 16 0x7420709290727064769274926092964292409072706476927492609290729642) = box26365_12_gram124_run0 :=
  box26365_12_gram124_run0_eq

def box26365_12_gram124 : Tree 12 := .close 16 0x7420709290727064769274926092964292409072706476927492609290729642
private theorem box26365_12_gram124_checked : box26365_12_gram124.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram123_left = true :=
  Tree.checkToFrom_close_eq box26365_12_gram124_run (by decide +kernel)

private def box26365_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram123_right.bind (run row26365Orientation.signs 8 0x72407420706476927492609296429042))).map Grid.toRows)
private def box26365_12_gram125_run0 : Option (Grid 12) := box26365_12_gram125_run0Rows.map Grid.ofRows
private theorem box26365_12_gram125_run0_eq : (box26365_12_gram123_right.bind (run row26365Orientation.signs 8 0x72407420706476927492609296429042)) = box26365_12_gram125_run0 := by decide +kernel

private theorem box26365_12_gram125_run : box26365_12_gram123_right.bind (run row26365Orientation.signs 8 0x72407420706476927492609296429042) = box26365_12_gram125_run0 :=
  box26365_12_gram125_run0_eq

def box26365_12_gram125 : Tree 12 := .close 8 0x72407420706476927492609296429042
private theorem box26365_12_gram125_checked : box26365_12_gram125.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram123_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram125_run (by decide +kernel)

def box26365_12_gram123 : Tree 12 := .split 3 0x706276427492 2 9 (-128964504984311) box26365_12_gram124 box26365_12_gram125
private theorem box26365_12_gram123_checked : box26365_12_gram123.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram122_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram123_run box26365_12_gram123_left_eq box26365_12_gram123_right_eq box26365_12_gram124_checked box26365_12_gram125_checked

private def box26365_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram122_right.bind (run row26365Orientation.signs 7 0x7420706476927492609296429042))).map Grid.toRows)
private def box26365_12_gram126_run0 : Option (Grid 12) := box26365_12_gram126_run0Rows.map Grid.ofRows
private theorem box26365_12_gram126_run0_eq : (box26365_12_gram122_right.bind (run row26365Orientation.signs 7 0x7420706476927492609296429042)) = box26365_12_gram126_run0 := by decide +kernel

private theorem box26365_12_gram126_run : box26365_12_gram122_right.bind (run row26365Orientation.signs 7 0x7420706476927492609296429042) = box26365_12_gram126_run0 :=
  box26365_12_gram126_run0_eq

def box26365_12_gram126 : Tree 12 := .close 7 0x7420706476927492609296429042
private theorem box26365_12_gram126_checked : box26365_12_gram126.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram122_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram126_run (by decide +kernel)

def box26365_12_gram122 : Tree 12 := .split 0 0x0 2 4 (-88232725492678) box26365_12_gram123 box26365_12_gram126
private theorem box26365_12_gram122_checked : box26365_12_gram122.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram112_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram122_run box26365_12_gram122_left_eq box26365_12_gram122_right_eq box26365_12_gram123_checked box26365_12_gram126_checked

def box26365_12_gram112 : Tree 12 := .split 0 0x0 2 9 (-140339654262072) box26365_12_gram113 box26365_12_gram122
private theorem box26365_12_gram112_checked : box26365_12_gram112.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box26365_12_gram112_run box26365_12_gram112_left_eq box26365_12_gram112_right_eq box26365_12_gram113_checked box26365_12_gram122_checked

private def box26365_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_12_gram111_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_12_gram127_run0 : Option (Grid 12) := box26365_12_gram127_run0Rows.map Grid.ofRows
private theorem box26365_12_gram127_run0_eq : (box26365_12_gram111_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_12_gram127_run0 := by decide +kernel

private theorem box26365_12_gram127_run : box26365_12_gram111_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_12_gram127_run0 :=
  box26365_12_gram127_run0_eq

def box26365_12_gram127 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_12_gram127_checked : box26365_12_gram127.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box26365_12_gram127_run (by decide +kernel)

def box26365_12_gram111 : Tree 12 := .split 0 0x0 2 4 (-69039356163708) box26365_12_gram112 box26365_12_gram127
private theorem box26365_12_gram111_checked : box26365_12_gram111.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram111_run box26365_12_gram111_left_eq box26365_12_gram111_right_eq box26365_12_gram112_checked box26365_12_gram127_checked

def box26365_12_gram97 : Tree 12 := .split 1 0x8462 2 9 (-163089952817595) box26365_12_gram98 box26365_12_gram111
theorem box26365_12_gram97_checked : box26365_12_gram97.checkToFrom row26365Orientation.signs (fun _ => false) box26365_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_12_gram97_run box26365_12_gram97_left_eq box26365_12_gram97_right_eq box26365_12_gram98_checked box26365_12_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
