module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_13_gram69_run : box26365_13_gram57_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram57_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram57_right

private def box26365_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram57_right 0 0 2 9 (-152310706543935) false).map Grid.toRows)
private def box26365_13_gram69_left : Option (Grid 12) := box26365_13_gram69_leftRows.map Grid.ofRows
private theorem box26365_13_gram69_left_eq : splitChild? row26365Orientation.signs box26365_13_gram57_right 0 0 2 9 (-152310706543935) false = box26365_13_gram69_left := by decide +kernel

private def box26365_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram57_right 0 0 2 9 (-152310706543935) true).map Grid.toRows)
private def box26365_13_gram69_right : Option (Grid 12) := box26365_13_gram69_rightRows.map Grid.ofRows
private theorem box26365_13_gram69_right_eq : splitChild? row26365Orientation.signs box26365_13_gram57_right 0 0 2 9 (-152310706543935) true = box26365_13_gram69_right := by decide +kernel

private theorem box26365_13_gram70_run : box26365_13_gram69_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram69_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram69_left

private def box26365_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram69_left 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram70_left : Option (Grid 12) := box26365_13_gram70_leftRows.map Grid.ofRows
private theorem box26365_13_gram70_left_eq : splitChild? row26365Orientation.signs box26365_13_gram69_left 0 0 2 4 (-114718709138019) false = box26365_13_gram70_left := by decide +kernel

private def box26365_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram69_left 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram70_right : Option (Grid 12) := box26365_13_gram70_rightRows.map Grid.ofRows
private theorem box26365_13_gram70_right_eq : splitChild? row26365Orientation.signs box26365_13_gram69_left 0 0 2 4 (-114718709138019) true = box26365_13_gram70_right := by decide +kernel

private def box26365_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram70_left.bind (run row26365Orientation.signs 10 0xa821a1656593a29770427492a962964232402140))).map Grid.toRows)
private def box26365_13_gram71_run0 : Option (Grid 12) := box26365_13_gram71_run0Rows.map Grid.ofRows
private theorem box26365_13_gram71_run0_eq : (box26365_13_gram70_left.bind (run row26365Orientation.signs 10 0xa821a1656593a29770427492a962964232402140)) = box26365_13_gram71_run0 := by decide +kernel

private theorem box26365_13_gram71_run : box26365_13_gram70_left.bind (run row26365Orientation.signs 10 0xa821a1656593a29770427492a962964232402140) = box26365_13_gram71_run0 :=
  box26365_13_gram71_run0_eq

private def box26365_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram71_run0 0 0 2 9 (-157975634473099) false).map Grid.toRows)
private def box26365_13_gram71_left : Option (Grid 12) := box26365_13_gram71_leftRows.map Grid.ofRows
private theorem box26365_13_gram71_left_eq : splitChild? row26365Orientation.signs box26365_13_gram71_run0 0 0 2 9 (-157975634473099) false = box26365_13_gram71_left := by decide +kernel

private def box26365_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram71_run0 0 0 2 9 (-157975634473099) true).map Grid.toRows)
private def box26365_13_gram71_right : Option (Grid 12) := box26365_13_gram71_rightRows.map Grid.ofRows
private theorem box26365_13_gram71_right_eq : splitChild? row26365Orientation.signs box26365_13_gram71_run0 0 0 2 9 (-157975634473099) true = box26365_13_gram71_right := by decide +kernel

private def box26365_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram71_left.bind (run row26365Orientation.signs 12 0x5293a82153219130a297a16565935293a742639290729642))).map Grid.toRows)
private def box26365_13_gram72_run0 : Option (Grid 12) := box26365_13_gram72_run0Rows.map Grid.ofRows
private theorem box26365_13_gram72_run0_eq : (box26365_13_gram71_left.bind (run row26365Orientation.signs 12 0x5293a82153219130a297a16565935293a742639290729642)) = box26365_13_gram72_run0 := by decide +kernel

private theorem box26365_13_gram72_run : box26365_13_gram71_left.bind (run row26365Orientation.signs 12 0x5293a82153219130a297a16565935293a742639290729642) = box26365_13_gram72_run0 :=
  box26365_13_gram72_run0_eq

private def box26365_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram72_run0 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram72_left : Option (Grid 12) := box26365_13_gram72_leftRows.map Grid.ofRows
private theorem box26365_13_gram72_left_eq : splitChild? row26365Orientation.signs box26365_13_gram72_run0 0 0 2 4 (-118559022093222) false = box26365_13_gram72_left := by decide +kernel

private def box26365_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram72_run0 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram72_right : Option (Grid 12) := box26365_13_gram72_rightRows.map Grid.ofRows
private theorem box26365_13_gram72_right_eq : splitChild? row26365Orientation.signs box26365_13_gram72_run0 0 0 2 4 (-118559022093222) true = box26365_13_gram72_right := by decide +kernel

private def box26365_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram72_left.bind (run row26365Orientation.signs 32 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b5328761a821532182b7a297b287b1a6a186a16561745293a74265a18761a26153217140a18671946194876452937642714270429140749296429042843232402140))).map Grid.toRows)
private def box26365_13_gram73_run0 : Option (Grid 12) := box26365_13_gram73_run0Rows.map Grid.ofRows
private theorem box26365_13_gram73_run0_eq : (box26365_13_gram72_left.bind (run row26365Orientation.signs 32 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b5328761a821532182b7a297b287b1a6a186a16561745293a74265a18761a26153217140a18671946194876452937642714270429140749296429042843232402140)) = box26365_13_gram73_run0 := by decide +kernel

private def box26365_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram73_run0.bind (run row26365Orientation.signs 29 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b532))).map Grid.toRows)
private def box26365_13_gram73_run32 : Option (Grid 12) := box26365_13_gram73_run32Rows.map Grid.ofRows
private theorem box26365_13_gram73_run32_eq : (box26365_13_gram73_run0.bind (run row26365Orientation.signs 29 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b532)) = box26365_13_gram73_run32 := by decide +kernel

private theorem box26365_13_gram73_run : box26365_13_gram72_left.bind (run row26365Orientation.signs 61 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b5328761a821532182b7a297b287b1a6a186a16561745293a74265a18761a26153217140a18671946194876452937642714270429140749296429042843232402140) = box26365_13_gram73_run32 :=
  run_from_eq row26365Orientation.signs 32 29 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b5328761a821532182b7a297b287b1a6a186a16561745293a74265a18761a26153217140a18671946194876452937642714270429140749296429042843232402140 box26365_13_gram73_run0_eq (box26365_13_gram73_run32_eq)

def box26365_13_gram73 : Tree 12 := .close 61 0x427676b4b483b392b382b972b472b932b681b281b287b1a6b1a5a16587b2b692b582b382b532853265a1b32185ba82b7b287b1a587b2b382b5328761a821532182b7a297b287b1a6a186a16561745293a74265a18761a26153217140a18671946194876452937642714270429140749296429042843232402140
private theorem box26365_13_gram73_checked : box26365_13_gram73.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram72_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram73_run (by decide +kernel)

private def box26365_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram72_right.bind (run row26365Orientation.signs 13 0x61a5659353212160934063406140a18661946094964290426042))).map Grid.toRows)
private def box26365_13_gram74_run0 : Option (Grid 12) := box26365_13_gram74_run0Rows.map Grid.ofRows
private theorem box26365_13_gram74_run0_eq : (box26365_13_gram72_right.bind (run row26365Orientation.signs 13 0x61a5659353212160934063406140a18661946094964290426042)) = box26365_13_gram74_run0 := by decide +kernel

private theorem box26365_13_gram74_run : box26365_13_gram72_right.bind (run row26365Orientation.signs 13 0x61a5659353212160934063406140a18661946094964290426042) = box26365_13_gram74_run0 :=
  box26365_13_gram74_run0_eq

def box26365_13_gram74 : Tree 12 := .close 13 0x61a5659353212160934063406140a18661946094964290426042
private theorem box26365_13_gram74_checked : box26365_13_gram74.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram74_run (by decide +kernel)

def box26365_13_gram72 : Tree 12 := .split 12 0x5293a82153219130a297a16565935293a742639290729642 2 4 (-118559022093222) box26365_13_gram73 box26365_13_gram74
private theorem box26365_13_gram72_checked : box26365_13_gram72.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram72_run box26365_13_gram72_left_eq box26365_13_gram72_right_eq box26365_13_gram73_checked box26365_13_gram74_checked

private def box26365_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram71_right.bind (run row26365Orientation.signs 19 0xa1866194529353219140a2975293904153219130a386a1656394659352937492639290729642))).map Grid.toRows)
private def box26365_13_gram75_run0 : Option (Grid 12) := box26365_13_gram75_run0Rows.map Grid.ofRows
private theorem box26365_13_gram75_run0_eq : (box26365_13_gram71_right.bind (run row26365Orientation.signs 19 0xa1866194529353219140a2975293904153219130a386a1656394659352937492639290729642)) = box26365_13_gram75_run0 := by decide +kernel

private theorem box26365_13_gram75_run : box26365_13_gram71_right.bind (run row26365Orientation.signs 19 0xa1866194529353219140a2975293904153219130a386a1656394659352937492639290729642) = box26365_13_gram75_run0 :=
  box26365_13_gram75_run0_eq

private def box26365_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram75_run0 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram75_left : Option (Grid 12) := box26365_13_gram75_leftRows.map Grid.ofRows
private theorem box26365_13_gram75_left_eq : splitChild? row26365Orientation.signs box26365_13_gram75_run0 0 0 2 4 (-118559022093222) false = box26365_13_gram75_left := by decide +kernel

private def box26365_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram75_run0 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram75_right : Option (Grid 12) := box26365_13_gram75_rightRows.map Grid.ofRows
private theorem box26365_13_gram75_right_eq : splitChild? row26365Orientation.signs box26365_13_gram75_run0 0 0 2 4 (-118559022093222) true = box26365_13_gram75_right := by decide +kernel

private def box26365_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram75_left.bind (run row26365Orientation.signs 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321a297a18691a56194876473645293a9627642a25153219140a297a386a186639461945293a953b69274926392a742964290428432a261a821a321532132402140))).map Grid.toRows)
private def box26365_13_gram76_run0 : Option (Grid 12) := box26365_13_gram76_run0Rows.map Grid.ofRows
private theorem box26365_13_gram76_run0_eq : (box26365_13_gram75_left.bind (run row26365Orientation.signs 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321a297a18691a56194876473645293a9627642a25153219140a297a386a186639461945293a953b69274926392a742964290428432a261a821a321532132402140)) = box26365_13_gram76_run0 := by decide +kernel

private def box26365_13_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram76_run0.bind (run row26365Orientation.signs 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321))).map Grid.toRows)
private def box26365_13_gram76_run32 : Option (Grid 12) := box26365_13_gram76_run32Rows.map Grid.ofRows
private theorem box26365_13_gram76_run32_eq : (box26365_13_gram76_run0.bind (run row26365Orientation.signs 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321)) = box26365_13_gram76_run32 := by decide +kernel

private def box26365_13_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram76_run32.bind (run row26365Orientation.signs 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194))).map Grid.toRows)
private def box26365_13_gram76_run64 : Option (Grid 12) := box26365_13_gram76_run64Rows.map Grid.ofRows
private theorem box26365_13_gram76_run64_eq : (box26365_13_gram76_run32.bind (run row26365Orientation.signs 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194)) = box26365_13_gram76_run64 := by decide +kernel

private theorem box26365_13_gram76_run : box26365_13_gram75_left.bind (run row26365Orientation.signs 96 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321a297a18691a56194876473645293a9627642a25153219140a297a386a186639461945293a953b69274926392a742964290428432a261a821a321532132402140) = box26365_13_gram76_run64 :=
  run_from_eq row26365Orientation.signs 32 64 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321a297a18691a56194876473645293a9627642a25153219140a297a386a186639461945293a953b69274926392a742964290428432a261a821a321532132402140 box26365_13_gram76_run0_eq (run_from_eq row26365Orientation.signs 32 32 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321 box26365_13_gram76_run32_eq (box26365_13_gram76_run64_eq))

def box26365_13_gram76 : Tree 12 := .close 96 0xb176b1a561a5a1956593b683b582b382b372a9627642b5328532b271a2515321329093407340634091407140742085ba82b7a297b1a6a186b1a5a16561942194709260929042b53265a187619041532191407140719691a5719461947092a962a25190419140a297b287a18691a561945293a953a962a742a2519041a3215321a297a18691a56194876473645293a9627642a25153219140a297a386a186639461945293a953b69274926392a742964290428432a261a821a321532132402140
private theorem box26365_13_gram76_checked : box26365_13_gram76.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram76_run (by decide +kernel)

private def box26365_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram75_right.bind (run row26365Orientation.signs 6 0x61a565939340634060949042))).map Grid.toRows)
private def box26365_13_gram77_run0 : Option (Grid 12) := box26365_13_gram77_run0Rows.map Grid.ofRows
private theorem box26365_13_gram77_run0_eq : (box26365_13_gram75_right.bind (run row26365Orientation.signs 6 0x61a565939340634060949042)) = box26365_13_gram77_run0 := by decide +kernel

private theorem box26365_13_gram77_run : box26365_13_gram75_right.bind (run row26365Orientation.signs 6 0x61a565939340634060949042) = box26365_13_gram77_run0 :=
  box26365_13_gram77_run0_eq

def box26365_13_gram77 : Tree 12 := .close 6 0x61a565939340634060949042
private theorem box26365_13_gram77_checked : box26365_13_gram77.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram77_run (by decide +kernel)

def box26365_13_gram75 : Tree 12 := .split 19 0xa1866194529353219140a2975293904153219130a386a1656394659352937492639290729642 2 4 (-118559022093222) box26365_13_gram76 box26365_13_gram77
private theorem box26365_13_gram75_checked : box26365_13_gram75.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram75_run box26365_13_gram75_left_eq box26365_13_gram75_right_eq box26365_13_gram76_checked box26365_13_gram77_checked

def box26365_13_gram71 : Tree 12 := .split 10 0xa821a1656593a29770427492a962964232402140 2 9 (-157975634473099) box26365_13_gram72 box26365_13_gram75
private theorem box26365_13_gram71_checked : box26365_13_gram71.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram71_run box26365_13_gram71_left_eq box26365_13_gram71_right_eq box26365_13_gram72_checked box26365_13_gram75_checked

private def box26365_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram70_right.bind (run row26365Orientation.signs 30 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8213290934063409140609490429130a297a16565939072a742704274929642))).map Grid.toRows)
private def box26365_13_gram78_run0 : Option (Grid 12) := box26365_13_gram78_run0Rows.map Grid.ofRows
private theorem box26365_13_gram78_run0_eq : (box26365_13_gram70_right.bind (run row26365Orientation.signs 30 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8213290934063409140609490429130a297a16565939072a742704274929642)) = box26365_13_gram78_run0 := by decide +kernel

private theorem box26365_13_gram78_run : box26365_13_gram70_right.bind (run row26365Orientation.signs 30 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8213290934063409140609490429130a297a16565939072a742704274929642) = box26365_13_gram78_run0 :=
  box26365_13_gram78_run0_eq

def box26365_13_gram78 : Tree 12 := .close 30 0xa195a962a1626142a261a951a2512140a186a1656194219465935293a8213290934063409140609490429130a297a16565939072a742704274929642
private theorem box26365_13_gram78_checked : box26365_13_gram78.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram78_run (by decide +kernel)

def box26365_13_gram70 : Tree 12 := .split 0 0x0 2 4 (-114718709138019) box26365_13_gram71 box26365_13_gram78
private theorem box26365_13_gram70_checked : box26365_13_gram70.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram70_run box26365_13_gram70_left_eq box26365_13_gram70_right_eq box26365_13_gram71_checked box26365_13_gram78_checked

private def box26365_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram69_right.bind (run row26365Orientation.signs 4 0xa165659374929642))).map Grid.toRows)
private def box26365_13_gram79_run0 : Option (Grid 12) := box26365_13_gram79_run0Rows.map Grid.ofRows
private theorem box26365_13_gram79_run0_eq : (box26365_13_gram69_right.bind (run row26365Orientation.signs 4 0xa165659374929642)) = box26365_13_gram79_run0 := by decide +kernel

private theorem box26365_13_gram79_run : box26365_13_gram69_right.bind (run row26365Orientation.signs 4 0xa165659374929642) = box26365_13_gram79_run0 :=
  box26365_13_gram79_run0_eq

private def box26365_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram79_run0 0 0 2 4 (-114718709138019) false).map Grid.toRows)
private def box26365_13_gram79_left : Option (Grid 12) := box26365_13_gram79_leftRows.map Grid.ofRows
private theorem box26365_13_gram79_left_eq : splitChild? row26365Orientation.signs box26365_13_gram79_run0 0 0 2 4 (-114718709138019) false = box26365_13_gram79_left := by decide +kernel

private def box26365_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram79_run0 0 0 2 4 (-114718709138019) true).map Grid.toRows)
private def box26365_13_gram79_right : Option (Grid 12) := box26365_13_gram79_rightRows.map Grid.ofRows
private theorem box26365_13_gram79_right_eq : splitChild? row26365Orientation.signs box26365_13_gram79_run0 0 0 2 4 (-114718709138019) true = box26365_13_gram79_right := by decide +kernel

private def box26365_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram79_left.bind (run row26365Orientation.signs 32 0xa8215321a16552935321529365a1532152935321a1865293a261a041a8215321a297a186a165619465935293a261a9519041a821532191409130a297a1865293804363929072a962964270428432a261a82132402140))).map Grid.toRows)
private def box26365_13_gram80_run0 : Option (Grid 12) := box26365_13_gram80_run0Rows.map Grid.ofRows
private theorem box26365_13_gram80_run0_eq : (box26365_13_gram79_left.bind (run row26365Orientation.signs 32 0xa8215321a16552935321529365a1532152935321a1865293a261a041a8215321a297a186a165619465935293a261a9519041a821532191409130a297a1865293804363929072a962964270428432a261a82132402140)) = box26365_13_gram80_run0 := by decide +kernel

private def box26365_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram80_run0.bind (run row26365Orientation.signs 11 0xa8215321a16552935321529365a1532152935321a186))).map Grid.toRows)
private def box26365_13_gram80_run32 : Option (Grid 12) := box26365_13_gram80_run32Rows.map Grid.ofRows
private theorem box26365_13_gram80_run32_eq : (box26365_13_gram80_run0.bind (run row26365Orientation.signs 11 0xa8215321a16552935321529365a1532152935321a186)) = box26365_13_gram80_run32 := by decide +kernel

private theorem box26365_13_gram80_run : box26365_13_gram79_left.bind (run row26365Orientation.signs 43 0xa8215321a16552935321529365a1532152935321a1865293a261a041a8215321a297a186a165619465935293a261a9519041a821532191409130a297a1865293804363929072a962964270428432a261a82132402140) = box26365_13_gram80_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xa8215321a16552935321529365a1532152935321a1865293a261a041a8215321a297a186a165619465935293a261a9519041a821532191409130a297a1865293804363929072a962964270428432a261a82132402140 box26365_13_gram80_run0_eq (box26365_13_gram80_run32_eq)

private def box26365_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram80_run32 0 0 2 9 (-146645778614771) false).map Grid.toRows)
private def box26365_13_gram80_left : Option (Grid 12) := box26365_13_gram80_leftRows.map Grid.ofRows
private theorem box26365_13_gram80_left_eq : splitChild? row26365Orientation.signs box26365_13_gram80_run32 0 0 2 9 (-146645778614771) false = box26365_13_gram80_left := by decide +kernel

private def box26365_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram80_run32 0 0 2 9 (-146645778614771) true).map Grid.toRows)
private def box26365_13_gram80_right : Option (Grid 12) := box26365_13_gram80_rightRows.map Grid.ofRows
private theorem box26365_13_gram80_right_eq : splitChild? row26365Orientation.signs box26365_13_gram80_run32 0 0 2 9 (-146645778614771) true = box26365_13_gram80_right := by decide +kernel

private def box26365_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram80_left.bind (run row26365Orientation.signs 13 0xa297a1866194a953a32153219140a38663945293639290729642))).map Grid.toRows)
private def box26365_13_gram81_run0 : Option (Grid 12) := box26365_13_gram81_run0Rows.map Grid.ofRows
private theorem box26365_13_gram81_run0_eq : (box26365_13_gram80_left.bind (run row26365Orientation.signs 13 0xa297a1866194a953a32153219140a38663945293639290729642)) = box26365_13_gram81_run0 := by decide +kernel

private theorem box26365_13_gram81_run : box26365_13_gram80_left.bind (run row26365Orientation.signs 13 0xa297a1866194a953a32153219140a38663945293639290729642) = box26365_13_gram81_run0 :=
  box26365_13_gram81_run0_eq

private def box26365_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram81_run0 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram81_left : Option (Grid 12) := box26365_13_gram81_leftRows.map Grid.ofRows
private theorem box26365_13_gram81_left_eq : splitChild? row26365Orientation.signs box26365_13_gram81_run0 0 0 2 4 (-118559022093222) false = box26365_13_gram81_left := by decide +kernel

private def box26365_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram81_run0 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram81_right : Option (Grid 12) := box26365_13_gram81_rightRows.map Grid.ofRows
private theorem box26365_13_gram81_right_eq : splitChild? row26365Orientation.signs box26365_13_gram81_run0 0 0 2 4 (-118559022093222) true = box26365_13_gram81_right := by decide +kernel

private def box26365_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram81_left.bind (run row26365Orientation.signs 31 0x8462826184318231329093406140214081a6a195619421946092a9629042a2519041a297a18691a561945293a953a96296426042a251a321532132402140))).map Grid.toRows)
private def box26365_13_gram82_run0 : Option (Grid 12) := box26365_13_gram82_run0Rows.map Grid.ofRows
private theorem box26365_13_gram82_run0_eq : (box26365_13_gram81_left.bind (run row26365Orientation.signs 31 0x8462826184318231329093406140214081a6a195619421946092a9629042a2519041a297a18691a561945293a953a96296426042a251a321532132402140)) = box26365_13_gram82_run0 := by decide +kernel

private theorem box26365_13_gram82_run : box26365_13_gram81_left.bind (run row26365Orientation.signs 31 0x8462826184318231329093406140214081a6a195619421946092a9629042a2519041a297a18691a561945293a953a96296426042a251a321532132402140) = box26365_13_gram82_run0 :=
  box26365_13_gram82_run0_eq

def box26365_13_gram82 : Tree 12 := .close 31 0x8462826184318231329093406140214081a6a195619421946092a9629042a2519041a297a18691a561945293a953a96296426042a251a321532132402140
private theorem box26365_13_gram82_checked : box26365_13_gram82.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram82_run (by decide +kernel)

private def box26365_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram81_right.bind (run row26365Orientation.signs 4 0xa251a18661949642))).map Grid.toRows)
private def box26365_13_gram83_run0 : Option (Grid 12) := box26365_13_gram83_run0Rows.map Grid.ofRows
private theorem box26365_13_gram83_run0_eq : (box26365_13_gram81_right.bind (run row26365Orientation.signs 4 0xa251a18661949642)) = box26365_13_gram83_run0 := by decide +kernel

private theorem box26365_13_gram83_run : box26365_13_gram81_right.bind (run row26365Orientation.signs 4 0xa251a18661949642) = box26365_13_gram83_run0 :=
  box26365_13_gram83_run0_eq

private def box26365_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram83_run0 0 0 2 9 (-149478242579353) false).map Grid.toRows)
private def box26365_13_gram83_left : Option (Grid 12) := box26365_13_gram83_leftRows.map Grid.ofRows
private theorem box26365_13_gram83_left_eq : splitChild? row26365Orientation.signs box26365_13_gram83_run0 0 0 2 9 (-149478242579353) false = box26365_13_gram83_left := by decide +kernel

private def box26365_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram83_run0 0 0 2 9 (-149478242579353) true).map Grid.toRows)
private def box26365_13_gram83_right : Option (Grid 12) := box26365_13_gram83_rightRows.map Grid.ofRows
private theorem box26365_13_gram83_right_eq : splitChild? row26365Orientation.signs box26365_13_gram83_run0 0 0 2 9 (-149478242579353) true = box26365_13_gram83_right := by decide +kernel

private def box26365_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram83_left.bind (run row26365Orientation.signs 15 0x931091a593646392a9629042a2519041a297a18691a561949072a9629642))).map Grid.toRows)
private def box26365_13_gram84_run0 : Option (Grid 12) := box26365_13_gram84_run0Rows.map Grid.ofRows
private theorem box26365_13_gram84_run0_eq : (box26365_13_gram83_left.bind (run row26365Orientation.signs 15 0x931091a593646392a9629042a2519041a297a18691a561949072a9629642)) = box26365_13_gram84_run0 := by decide +kernel

private theorem box26365_13_gram84_run : box26365_13_gram83_left.bind (run row26365Orientation.signs 15 0x931091a593646392a9629042a2519041a297a18691a561949072a9629642) = box26365_13_gram84_run0 :=
  box26365_13_gram84_run0_eq

def box26365_13_gram84 : Tree 12 := .close 15 0x931091a593646392a9629042a2519041a297a18691a561949072a9629642
private theorem box26365_13_gram84_checked : box26365_13_gram84.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram84_run (by decide +kernel)

private def box26365_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram83_right.bind (run row26365Orientation.signs 7 0x209770929042904191a5a9629642))).map Grid.toRows)
private def box26365_13_gram85_run0 : Option (Grid 12) := box26365_13_gram85_run0Rows.map Grid.ofRows
private theorem box26365_13_gram85_run0_eq : (box26365_13_gram83_right.bind (run row26365Orientation.signs 7 0x209770929042904191a5a9629642)) = box26365_13_gram85_run0 := by decide +kernel

private theorem box26365_13_gram85_run : box26365_13_gram83_right.bind (run row26365Orientation.signs 7 0x209770929042904191a5a9629642) = box26365_13_gram85_run0 :=
  box26365_13_gram85_run0_eq

def box26365_13_gram85 : Tree 12 := .close 7 0x209770929042904191a5a9629642
private theorem box26365_13_gram85_checked : box26365_13_gram85.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram85_run (by decide +kernel)

def box26365_13_gram83 : Tree 12 := .split 4 0xa251a18661949642 2 9 (-149478242579353) box26365_13_gram84 box26365_13_gram85
private theorem box26365_13_gram83_checked : box26365_13_gram83.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram83_run box26365_13_gram83_left_eq box26365_13_gram83_right_eq box26365_13_gram84_checked box26365_13_gram85_checked

def box26365_13_gram81 : Tree 12 := .split 13 0xa297a1866194a953a32153219140a38663945293639290729642 2 4 (-118559022093222) box26365_13_gram82 box26365_13_gram83
private theorem box26365_13_gram81_checked : box26365_13_gram81.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram80_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram81_run box26365_13_gram81_left_eq box26365_13_gram81_right_eq box26365_13_gram82_checked box26365_13_gram83_checked

private def box26365_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram80_right.bind (run row26365Orientation.signs 32 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a96265a1a321a297a165a953a96265a1a321a297a165a953a96265a1a251a321a297a186a1656194a95365a1a251a3219140a386a186639461945293639290729642))).map Grid.toRows)
private def box26365_13_gram86_run0 : Option (Grid 12) := box26365_13_gram86_run0Rows.map Grid.ofRows
private theorem box26365_13_gram86_run0_eq : (box26365_13_gram80_right.bind (run row26365Orientation.signs 32 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a96265a1a321a297a165a953a96265a1a321a297a165a953a96265a1a251a321a297a186a1656194a95365a1a251a3219140a386a186639461945293639290729642)) = box26365_13_gram86_run0 := by decide +kernel

private def box26365_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram86_run0.bind (run row26365Orientation.signs 32 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a962))).map Grid.toRows)
private def box26365_13_gram86_run32 : Option (Grid 12) := box26365_13_gram86_run32Rows.map Grid.ofRows
private theorem box26365_13_gram86_run32_eq : (box26365_13_gram86_run0.bind (run row26365Orientation.signs 32 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a962)) = box26365_13_gram86_run32 := by decide +kernel

private theorem box26365_13_gram86_run : box26365_13_gram80_right.bind (run row26365Orientation.signs 64 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a96265a1a321a297a165a953a96265a1a321a297a165a953a96265a1a251a321a297a186a1656194a95365a1a251a3219140a386a186639461945293639290729642) = box26365_13_gram86_run32 :=
  run_from_eq row26365Orientation.signs 32 32 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a96265a1a321a297a165a953a96265a1a321a297a165a953a96265a1a251a321a297a186a1656194a95365a1a251a3219140a386a186639461945293639290729642 box26365_13_gram86_run0_eq (box26365_13_gram86_run32_eq)

private def box26365_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram86_run32 0 0 2 4 (-118559022093222) false).map Grid.toRows)
private def box26365_13_gram86_left : Option (Grid 12) := box26365_13_gram86_leftRows.map Grid.ofRows
private theorem box26365_13_gram86_left_eq : splitChild? row26365Orientation.signs box26365_13_gram86_run32 0 0 2 4 (-118559022093222) false = box26365_13_gram86_left := by decide +kernel

private def box26365_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram86_run32 0 0 2 4 (-118559022093222) true).map Grid.toRows)
private def box26365_13_gram86_right : Option (Grid 12) := box26365_13_gram86_rightRows.map Grid.ofRows
private theorem box26365_13_gram86_right_eq : splitChild? row26365Orientation.signs box26365_13_gram86_run32 0 0 2 4 (-118559022093222) true = box26365_13_gram86_right := by decide +kernel

private def box26365_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram86_left.bind (run row26365Orientation.signs 15 0x91a6a186a1956194a962a951a25191a5a1955293a9629642a25132402140))).map Grid.toRows)
private def box26365_13_gram87_run0 : Option (Grid 12) := box26365_13_gram87_run0Rows.map Grid.ofRows
private theorem box26365_13_gram87_run0_eq : (box26365_13_gram86_left.bind (run row26365Orientation.signs 15 0x91a6a186a1956194a962a951a25191a5a1955293a9629642a25132402140)) = box26365_13_gram87_run0 := by decide +kernel

private theorem box26365_13_gram87_run : box26365_13_gram86_left.bind (run row26365Orientation.signs 15 0x91a6a186a1956194a962a951a25191a5a1955293a9629642a25132402140) = box26365_13_gram87_run0 :=
  box26365_13_gram87_run0_eq

def box26365_13_gram87 : Tree 12 := .close 15 0x91a6a186a1956194a962a951a25191a5a1955293a9629642a25132402140
private theorem box26365_13_gram87_checked : box26365_13_gram87.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram87_run (by decide +kernel)

private def box26365_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram86_right.bind (run row26365Orientation.signs 32 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186a086a076a195619421945293a04370926092a96276429042a951a251904153219140a297a18691a5a165619421947364659376927492a9629642a25190419140))).map Grid.toRows)
private def box26365_13_gram88_run0 : Option (Grid 12) := box26365_13_gram88_run0Rows.map Grid.ofRows
private theorem box26365_13_gram88_run0_eq : (box26365_13_gram86_right.bind (run row26365Orientation.signs 32 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186a086a076a195619421945293a04370926092a96276429042a951a251904153219140a297a18691a5a165619421947364659376927492a9629642a25190419140)) = box26365_13_gram88_run0 := by decide +kernel

private def box26365_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram88_run0.bind (run row26365Orientation.signs 32 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186))).map Grid.toRows)
private def box26365_13_gram88_run32 : Option (Grid 12) := box26365_13_gram88_run32Rows.map Grid.ofRows
private theorem box26365_13_gram88_run32_eq : (box26365_13_gram88_run0.bind (run row26365Orientation.signs 32 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186)) = box26365_13_gram88_run32 := by decide +kernel

private def box26365_13_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram88_run32.bind (run row26365Orientation.signs 2 0xa095a065))).map Grid.toRows)
private def box26365_13_gram88_run64 : Option (Grid 12) := box26365_13_gram88_run64Rows.map Grid.ofRows
private theorem box26365_13_gram88_run64_eq : (box26365_13_gram88_run32.bind (run row26365Orientation.signs 2 0xa095a065)) = box26365_13_gram88_run64 := by decide +kernel

private theorem box26365_13_gram88_run : box26365_13_gram86_right.bind (run row26365Orientation.signs 66 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186a086a076a195619421945293a04370926092a96276429042a951a251904153219140a297a18691a5a165619421947364659376927492a9629642a25190419140) = box26365_13_gram88_run64 :=
  run_from_eq row26365Orientation.signs 32 34 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186a086a076a195619421945293a04370926092a96276429042a951a251904153219140a297a18691a5a165619421947364659376927492a9629642a25190419140 box26365_13_gram88_run0_eq (run_from_eq row26365Orientation.signs 32 2 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186 box26365_13_gram88_run32_eq (box26365_13_gram88_run64_eq))

def box26365_13_gram88 : Tree 12 := .close 66 0xa095a065a0945094657475935093749260929072a9629642764290426042753265a15491a291a95153213270a960a46096409340734092409140614021407420a297a186a086a076a195619421945293a04370926092a96276429042a951a251904153219140a297a18691a5a165619421947364659376927492a9629642a25190419140
private theorem box26365_13_gram88_checked : box26365_13_gram88.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram88_run (by decide +kernel)

def box26365_13_gram86 : Tree 12 := .split 64 0xa18691a56194a962a2519041a297a18691a56194a962a2519140a18661949041914091a5a962a2519041a297a1866194a95391a5a962a321a297a165a953a96265a1a321a297a165a953a96265a1a321a297a165a953a96265a1a251a321a297a186a1656194a95365a1a251a3219140a386a186639461945293639290729642 2 4 (-118559022093222) box26365_13_gram87 box26365_13_gram88
private theorem box26365_13_gram86_checked : box26365_13_gram86.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram80_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram86_run box26365_13_gram86_left_eq box26365_13_gram86_right_eq box26365_13_gram87_checked box26365_13_gram88_checked

def box26365_13_gram80 : Tree 12 := .split 43 0xa8215321a16552935321529365a1532152935321a1865293a261a041a8215321a297a186a165619465935293a261a9519041a821532191409130a297a1865293804363929072a962964270428432a261a82132402140 2 9 (-146645778614771) box26365_13_gram81 box26365_13_gram86
private theorem box26365_13_gram80_checked : box26365_13_gram80.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram79_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram80_run box26365_13_gram80_left_eq box26365_13_gram80_right_eq box26365_13_gram81_checked box26365_13_gram86_checked

private def box26365_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram79_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_13_gram89_run0 : Option (Grid 12) := box26365_13_gram89_run0Rows.map Grid.ofRows
private theorem box26365_13_gram89_run0_eq : (box26365_13_gram79_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_13_gram89_run0 := by decide +kernel

private theorem box26365_13_gram89_run : box26365_13_gram79_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_13_gram89_run0 :=
  box26365_13_gram89_run0_eq

private def box26365_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram89_run0 0 0 2 9 (-146645778614771) false).map Grid.toRows)
private def box26365_13_gram89_left : Option (Grid 12) := box26365_13_gram89_leftRows.map Grid.ofRows
private theorem box26365_13_gram89_left_eq : splitChild? row26365Orientation.signs box26365_13_gram89_run0 0 0 2 9 (-146645778614771) false = box26365_13_gram89_left := by decide +kernel

private def box26365_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram89_run0 0 0 2 9 (-146645778614771) true).map Grid.toRows)
private def box26365_13_gram89_right : Option (Grid 12) := box26365_13_gram89_rightRows.map Grid.ofRows
private theorem box26365_13_gram89_right_eq : splitChild? row26365Orientation.signs box26365_13_gram89_run0 0 0 2 9 (-146645778614771) true = box26365_13_gram89_right := by decide +kernel

private def box26365_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram89_left.bind (run row26365Orientation.signs 17 0x61a565935391934063409140a186619460949042a82191409130a297639290729642))).map Grid.toRows)
private def box26365_13_gram90_run0 : Option (Grid 12) := box26365_13_gram90_run0Rows.map Grid.ofRows
private theorem box26365_13_gram90_run0_eq : (box26365_13_gram89_left.bind (run row26365Orientation.signs 17 0x61a565935391934063409140a186619460949042a82191409130a297639290729642)) = box26365_13_gram90_run0 := by decide +kernel

private theorem box26365_13_gram90_run : box26365_13_gram89_left.bind (run row26365Orientation.signs 17 0x61a565935391934063409140a186619460949042a82191409130a297639290729642) = box26365_13_gram90_run0 :=
  box26365_13_gram90_run0_eq

def box26365_13_gram90 : Tree 12 := .close 17 0x61a565935391934063409140a186619460949042a82191409130a297639290729642
private theorem box26365_13_gram90_checked : box26365_13_gram90.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram90_run (by decide +kernel)

private def box26365_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram89_right.bind (run row26365Orientation.signs 5 0x94209042907270929072))).map Grid.toRows)
private def box26365_13_gram91_run0 : Option (Grid 12) := box26365_13_gram91_run0Rows.map Grid.ofRows
private theorem box26365_13_gram91_run0_eq : (box26365_13_gram89_right.bind (run row26365Orientation.signs 5 0x94209042907270929072)) = box26365_13_gram91_run0 := by decide +kernel

private theorem box26365_13_gram91_run : box26365_13_gram89_right.bind (run row26365Orientation.signs 5 0x94209042907270929072) = box26365_13_gram91_run0 :=
  box26365_13_gram91_run0_eq

def box26365_13_gram91 : Tree 12 := .close 5 0x94209042907270929072
private theorem box26365_13_gram91_checked : box26365_13_gram91.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram91_run (by decide +kernel)

def box26365_13_gram89 : Tree 12 := .split 2 0x70427492 2 9 (-146645778614771) box26365_13_gram90 box26365_13_gram91
private theorem box26365_13_gram89_checked : box26365_13_gram89.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram79_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram89_run box26365_13_gram89_left_eq box26365_13_gram89_right_eq box26365_13_gram90_checked box26365_13_gram91_checked

def box26365_13_gram79 : Tree 12 := .split 4 0xa165659374929642 2 4 (-114718709138019) box26365_13_gram80 box26365_13_gram89
private theorem box26365_13_gram79_checked : box26365_13_gram79.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram79_run box26365_13_gram79_left_eq box26365_13_gram79_right_eq box26365_13_gram80_checked box26365_13_gram89_checked

def box26365_13_gram69 : Tree 12 := .split 0 0x0 2 9 (-152310706543935) box26365_13_gram70 box26365_13_gram79
theorem box26365_13_gram69_checked : box26365_13_gram69.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram69_run box26365_13_gram69_left_eq box26365_13_gram69_right_eq box26365_13_gram70_checked box26365_13_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
