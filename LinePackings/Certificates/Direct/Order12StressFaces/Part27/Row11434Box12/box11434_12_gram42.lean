module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Box12.Bounds

/-! # Gram checks for row 11434 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11434_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram0_right.bind (run row11434Orientation.signs 4 0x8695976576545062))).map Grid.toRows)
private def box11434_12_gram42_run0 : Option (Grid 12) := box11434_12_gram42_run0Rows.map Grid.ofRows
private theorem box11434_12_gram42_run0_eq : (box11434_12_gram0_right.bind (run row11434Orientation.signs 4 0x8695976576545062)) = box11434_12_gram42_run0 := by decide +kernel

private theorem box11434_12_gram42_run : box11434_12_gram0_right.bind (run row11434Orientation.signs 4 0x8695976576545062) = box11434_12_gram42_run0 :=
  box11434_12_gram42_run0_eq

private def box11434_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram42_run0 0 0 5 9 (80415948859140) false).map Grid.toRows)
private def box11434_12_gram42_left : Option (Grid 12) := box11434_12_gram42_leftRows.map Grid.ofRows
private theorem box11434_12_gram42_left_eq : splitChild? row11434Orientation.signs box11434_12_gram42_run0 0 0 5 9 (80415948859140) false = box11434_12_gram42_left := by decide +kernel

private def box11434_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram42_run0 0 0 5 9 (80415948859140) true).map Grid.toRows)
private def box11434_12_gram42_right : Option (Grid 12) := box11434_12_gram42_rightRows.map Grid.ofRows
private theorem box11434_12_gram42_right_eq : splitChild? row11434Orientation.signs box11434_12_gram42_run0 0 0 5 9 (80415948859140) true = box11434_12_gram42_right := by decide +kernel

private def box11434_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram42_left.bind (run row11434Orientation.signs 4 0x85a682a6a26565b9))).map Grid.toRows)
private def box11434_12_gram43_run0 : Option (Grid 12) := box11434_12_gram43_run0Rows.map Grid.ofRows
private theorem box11434_12_gram43_run0_eq : (box11434_12_gram42_left.bind (run row11434Orientation.signs 4 0x85a682a6a26565b9)) = box11434_12_gram43_run0 := by decide +kernel

private theorem box11434_12_gram43_run : box11434_12_gram42_left.bind (run row11434Orientation.signs 4 0x85a682a6a26565b9) = box11434_12_gram43_run0 :=
  box11434_12_gram43_run0_eq

private def box11434_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram43_run0 0 0 5 9 (53502055171799) false).map Grid.toRows)
private def box11434_12_gram43_left : Option (Grid 12) := box11434_12_gram43_leftRows.map Grid.ofRows
private theorem box11434_12_gram43_left_eq : splitChild? row11434Orientation.signs box11434_12_gram43_run0 0 0 5 9 (53502055171799) false = box11434_12_gram43_left := by decide +kernel

private def box11434_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram43_run0 0 0 5 9 (53502055171799) true).map Grid.toRows)
private def box11434_12_gram43_right : Option (Grid 12) := box11434_12_gram43_rightRows.map Grid.ofRows
private theorem box11434_12_gram43_right_eq : splitChild? row11434Orientation.signs box11434_12_gram43_run0 0 0 5 9 (53502055171799) true = box11434_12_gram43_right := by decide +kernel

private def box11434_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram43_left.bind (run row11434Orientation.signs 1 0xb295))).map Grid.toRows)
private def box11434_12_gram44_run0 : Option (Grid 12) := box11434_12_gram44_run0Rows.map Grid.ofRows
private theorem box11434_12_gram44_run0_eq : (box11434_12_gram43_left.bind (run row11434Orientation.signs 1 0xb295)) = box11434_12_gram44_run0 := by decide +kernel

private theorem box11434_12_gram44_run : box11434_12_gram43_left.bind (run row11434Orientation.signs 1 0xb295) = box11434_12_gram44_run0 :=
  box11434_12_gram44_run0_eq

private def box11434_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram44_run0 0 0 5 6 (135237807830974) false).map Grid.toRows)
private def box11434_12_gram44_left : Option (Grid 12) := box11434_12_gram44_leftRows.map Grid.ofRows
private theorem box11434_12_gram44_left_eq : splitChild? row11434Orientation.signs box11434_12_gram44_run0 0 0 5 6 (135237807830974) false = box11434_12_gram44_left := by decide +kernel

private def box11434_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram44_run0 0 0 5 6 (135237807830974) true).map Grid.toRows)
private def box11434_12_gram44_right : Option (Grid 12) := box11434_12_gram44_rightRows.map Grid.ofRows
private theorem box11434_12_gram44_right_eq : splitChild? row11434Orientation.signs box11434_12_gram44_run0 0 0 5 6 (135237807830974) true = box11434_12_gram44_right := by decide +kernel

private def box11434_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram44_left.bind (run row11434Orientation.signs 6 0xb085879285ba82bab596a265))).map Grid.toRows)
private def box11434_12_gram45_run0 : Option (Grid 12) := box11434_12_gram45_run0Rows.map Grid.ofRows
private theorem box11434_12_gram45_run0_eq : (box11434_12_gram44_left.bind (run row11434Orientation.signs 6 0xb085879285ba82bab596a265)) = box11434_12_gram45_run0 := by decide +kernel

private theorem box11434_12_gram45_run : box11434_12_gram44_left.bind (run row11434Orientation.signs 6 0xb085879285ba82bab596a265) = box11434_12_gram45_run0 :=
  box11434_12_gram45_run0_eq

private def box11434_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram45_run0 0 0 5 9 (40045108328128) false).map Grid.toRows)
private def box11434_12_gram45_left : Option (Grid 12) := box11434_12_gram45_leftRows.map Grid.ofRows
private theorem box11434_12_gram45_left_eq : splitChild? row11434Orientation.signs box11434_12_gram45_run0 0 0 5 9 (40045108328128) false = box11434_12_gram45_left := by decide +kernel

private def box11434_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_12_gram45_run0 0 0 5 9 (40045108328128) true).map Grid.toRows)
private def box11434_12_gram45_right : Option (Grid 12) := box11434_12_gram45_rightRows.map Grid.ofRows
private theorem box11434_12_gram45_right_eq : splitChild? row11434Orientation.signs box11434_12_gram45_run0 0 0 5 9 (40045108328128) true = box11434_12_gram45_right := by decide +kernel

private def box11434_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram45_left.bind (run row11434Orientation.signs 17 0x8231213032102183817232102187879282ba92a6ba96b27676958295a9659754a952))).map Grid.toRows)
private def box11434_12_gram46_run0 : Option (Grid 12) := box11434_12_gram46_run0Rows.map Grid.ofRows
private theorem box11434_12_gram46_run0_eq : (box11434_12_gram45_left.bind (run row11434Orientation.signs 17 0x8231213032102183817232102187879282ba92a6ba96b27676958295a9659754a952)) = box11434_12_gram46_run0 := by decide +kernel

private theorem box11434_12_gram46_run : box11434_12_gram45_left.bind (run row11434Orientation.signs 17 0x8231213032102183817232102187879282ba92a6ba96b27676958295a9659754a952) = box11434_12_gram46_run0 :=
  box11434_12_gram46_run0_eq

def box11434_12_gram46 : Tree 12 := .close 17 0x8231213032102183817232102187879282ba92a6ba96b27676958295a9659754a952
private theorem box11434_12_gram46_checked : box11434_12_gram46.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box11434_12_gram46_run (by decide +kernel)

private def box11434_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram45_right.bind (run row11434Orientation.signs 25 0x8230321082baa2b8ba96a9652183a9b28231b2802130321082ba2187b2768792b082817282ba76b997b6b276b29582959765))).map Grid.toRows)
private def box11434_12_gram47_run0 : Option (Grid 12) := box11434_12_gram47_run0Rows.map Grid.ofRows
private theorem box11434_12_gram47_run0_eq : (box11434_12_gram45_right.bind (run row11434Orientation.signs 25 0x8230321082baa2b8ba96a9652183a9b28231b2802130321082ba2187b2768792b082817282ba76b997b6b276b29582959765)) = box11434_12_gram47_run0 := by decide +kernel

private theorem box11434_12_gram47_run : box11434_12_gram45_right.bind (run row11434Orientation.signs 25 0x8230321082baa2b8ba96a9652183a9b28231b2802130321082ba2187b2768792b082817282ba76b997b6b276b29582959765) = box11434_12_gram47_run0 :=
  box11434_12_gram47_run0_eq

def box11434_12_gram47 : Tree 12 := .close 25 0x8230321082baa2b8ba96a9652183a9b28231b2802130321082ba2187b2768792b082817282ba76b997b6b276b29582959765
private theorem box11434_12_gram47_checked : box11434_12_gram47.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram47_run (by decide +kernel)

def box11434_12_gram45 : Tree 12 := .split 6 0xb085879285ba82bab596a265 5 9 (40045108328128) box11434_12_gram46 box11434_12_gram47
private theorem box11434_12_gram45_checked : box11434_12_gram45.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram45_run box11434_12_gram45_left_eq box11434_12_gram45_right_eq box11434_12_gram46_checked box11434_12_gram47_checked

private def box11434_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram44_right.bind (run row11434Orientation.signs 2 0x70417465))).map Grid.toRows)
private def box11434_12_gram48_run0 : Option (Grid 12) := box11434_12_gram48_run0Rows.map Grid.ofRows
private theorem box11434_12_gram48_run0_eq : (box11434_12_gram44_right.bind (run row11434Orientation.signs 2 0x70417465)) = box11434_12_gram48_run0 := by decide +kernel

private theorem box11434_12_gram48_run : box11434_12_gram44_right.bind (run row11434Orientation.signs 2 0x70417465) = box11434_12_gram48_run0 :=
  box11434_12_gram48_run0_eq

def box11434_12_gram48 : Tree 12 := .close 2 0x70417465
private theorem box11434_12_gram48_checked : box11434_12_gram48.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram48_run (by decide +kernel)

def box11434_12_gram44 : Tree 12 := .split 1 0xb295 5 6 (135237807830974) box11434_12_gram45 box11434_12_gram48
private theorem box11434_12_gram44_checked : box11434_12_gram44.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram44_run box11434_12_gram44_left_eq box11434_12_gram44_right_eq box11434_12_gram45_checked box11434_12_gram48_checked

private def box11434_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram43_right.bind (run row11434Orientation.signs 31 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b276869582959765))).map Grid.toRows)
private def box11434_12_gram49_run0 : Option (Grid 12) := box11434_12_gram49_run0Rows.map Grid.ofRows
private theorem box11434_12_gram49_run0_eq : (box11434_12_gram43_right.bind (run row11434Orientation.signs 31 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b276869582959765)) = box11434_12_gram49_run0 := by decide +kernel

private theorem box11434_12_gram49_run : box11434_12_gram43_right.bind (run row11434Orientation.signs 31 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b276869582959765) = box11434_12_gram49_run0 :=
  box11434_12_gram49_run0_eq

def box11434_12_gram49 : Tree 12 := .close 31 0x82312130321082baa2b82187b2768792817282712130321082ba76b9218797b682a6b276a2658792817282ba76b965b9a2b897b68796b276869582959765
private theorem box11434_12_gram49_checked : box11434_12_gram49.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram49_run (by decide +kernel)

def box11434_12_gram43 : Tree 12 := .split 4 0x85a682a6a26565b9 5 9 (53502055171799) box11434_12_gram44 box11434_12_gram49
private theorem box11434_12_gram43_checked : box11434_12_gram43.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box11434_12_gram43_run box11434_12_gram43_left_eq box11434_12_gram43_right_eq box11434_12_gram44_checked box11434_12_gram49_checked

private def box11434_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_12_gram42_right.bind (run row11434Orientation.signs 4 0x97b676b997b69765))).map Grid.toRows)
private def box11434_12_gram50_run0 : Option (Grid 12) := box11434_12_gram50_run0Rows.map Grid.ofRows
private theorem box11434_12_gram50_run0_eq : (box11434_12_gram42_right.bind (run row11434Orientation.signs 4 0x97b676b997b69765)) = box11434_12_gram50_run0 := by decide +kernel

private theorem box11434_12_gram50_run : box11434_12_gram42_right.bind (run row11434Orientation.signs 4 0x97b676b997b69765) = box11434_12_gram50_run0 :=
  box11434_12_gram50_run0_eq

def box11434_12_gram50 : Tree 12 := .close 4 0x97b676b997b69765
private theorem box11434_12_gram50_checked : box11434_12_gram50.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box11434_12_gram50_run (by decide +kernel)

def box11434_12_gram42 : Tree 12 := .split 4 0x8695976576545062 5 9 (80415948859140) box11434_12_gram43 box11434_12_gram50
theorem box11434_12_gram42_checked : box11434_12_gram42.checkToFrom row11434Orientation.signs (fun _ => false) box11434_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_12_gram42_run box11434_12_gram42_left_eq box11434_12_gram42_right_eq box11434_12_gram43_checked box11434_12_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
