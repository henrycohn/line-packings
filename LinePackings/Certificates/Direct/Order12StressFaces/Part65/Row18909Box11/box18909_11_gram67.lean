module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_11_gram67_run : box18909_11_gram49_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram49_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram49_right

private def box18909_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram49_right 0 0 1 9 (55013483816505) false).map Grid.toRows)
private def box18909_11_gram67_left : Option (Grid 12) := box18909_11_gram67_leftRows.map Grid.ofRows
private theorem box18909_11_gram67_left_eq : splitChild? row18909Orientation.signs box18909_11_gram49_right 0 0 1 9 (55013483816505) false = box18909_11_gram67_left := by decide +kernel

private def box18909_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram49_right 0 0 1 9 (55013483816505) true).map Grid.toRows)
private def box18909_11_gram67_right : Option (Grid 12) := box18909_11_gram67_rightRows.map Grid.ofRows
private theorem box18909_11_gram67_right_eq : splitChild? row18909Orientation.signs box18909_11_gram49_right 0 0 1 9 (55013483816505) true = box18909_11_gram67_right := by decide +kernel

private def box18909_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram67_left.bind (run row18909Orientation.signs 2 0x43919051))).map Grid.toRows)
private def box18909_11_gram68_run0 : Option (Grid 12) := box18909_11_gram68_run0Rows.map Grid.ofRows
private theorem box18909_11_gram68_run0_eq : (box18909_11_gram67_left.bind (run row18909Orientation.signs 2 0x43919051)) = box18909_11_gram68_run0 := by decide +kernel

private theorem box18909_11_gram68_run : box18909_11_gram67_left.bind (run row18909Orientation.signs 2 0x43919051) = box18909_11_gram68_run0 :=
  box18909_11_gram68_run0_eq

private def box18909_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram68_run0 0 0 3 9 (-82239524980711) false).map Grid.toRows)
private def box18909_11_gram68_left : Option (Grid 12) := box18909_11_gram68_leftRows.map Grid.ofRows
private theorem box18909_11_gram68_left_eq : splitChild? row18909Orientation.signs box18909_11_gram68_run0 0 0 3 9 (-82239524980711) false = box18909_11_gram68_left := by decide +kernel

private def box18909_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram68_run0 0 0 3 9 (-82239524980711) true).map Grid.toRows)
private def box18909_11_gram68_right : Option (Grid 12) := box18909_11_gram68_rightRows.map Grid.ofRows
private theorem box18909_11_gram68_right_eq : splitChild? row18909Orientation.signs box18909_11_gram68_run0 0 0 3 9 (-82239524980711) true = box18909_11_gram68_right := by decide +kernel

private def box18909_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram68_left.bind (run row18909Orientation.signs 7 0xa175759163906397759371939031))).map Grid.toRows)
private def box18909_11_gram69_run0 : Option (Grid 12) := box18909_11_gram69_run0Rows.map Grid.ofRows
private theorem box18909_11_gram69_run0_eq : (box18909_11_gram68_left.bind (run row18909Orientation.signs 7 0xa175759163906397759371939031)) = box18909_11_gram69_run0 := by decide +kernel

private theorem box18909_11_gram69_run : box18909_11_gram68_left.bind (run row18909Orientation.signs 7 0xa175759163906397759371939031) = box18909_11_gram69_run0 :=
  box18909_11_gram69_run0_eq

private def box18909_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram69_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram69_left : Option (Grid 12) := box18909_11_gram69_leftRows.map Grid.ofRows
private theorem box18909_11_gram69_left_eq : splitChild? row18909Orientation.signs box18909_11_gram69_run0 0 0 5 9 (49211745691177) false = box18909_11_gram69_left := by decide +kernel

private def box18909_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram69_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram69_right : Option (Grid 12) := box18909_11_gram69_rightRows.map Grid.ofRows
private theorem box18909_11_gram69_right_eq : splitChild? row18909Orientation.signs box18909_11_gram69_run0 0 0 5 9 (49211745691177) true = box18909_11_gram69_right := by decide +kernel

private def box18909_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram69_left.bind (run row18909Orientation.signs 16 0xa195a971a195a971a195a971a19561526532a9713210a195659321535391a971))).map Grid.toRows)
private def box18909_11_gram70_run0 : Option (Grid 12) := box18909_11_gram70_run0Rows.map Grid.ofRows
private theorem box18909_11_gram70_run0_eq : (box18909_11_gram69_left.bind (run row18909Orientation.signs 16 0xa195a971a195a971a195a971a19561526532a9713210a195659321535391a971)) = box18909_11_gram70_run0 := by decide +kernel

private theorem box18909_11_gram70_run : box18909_11_gram69_left.bind (run row18909Orientation.signs 16 0xa195a971a195a971a195a971a19561526532a9713210a195659321535391a971) = box18909_11_gram70_run0 :=
  box18909_11_gram70_run0_eq

private def box18909_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram70_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram70_left : Option (Grid 12) := box18909_11_gram70_leftRows.map Grid.ofRows
private theorem box18909_11_gram70_left_eq : splitChild? row18909Orientation.signs box18909_11_gram70_run0 0 0 1 9 (40254727110801) false = box18909_11_gram70_left := by decide +kernel

private def box18909_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram70_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram70_right : Option (Grid 12) := box18909_11_gram70_rightRows.map Grid.ofRows
private theorem box18909_11_gram70_right_eq : splitChild? row18909Orientation.signs box18909_11_gram70_run0 0 0 1 9 (40254727110801) true = box18909_11_gram70_right := by decide +kernel

private def box18909_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram70_left.bind (run row18909Orientation.signs 32 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a1956532a891a691a971984021303210a19561959853865321536532a97190514051854150315021213032106395a1956194719321538143549153914391a9719031))).map Grid.toRows)
private def box18909_11_gram71_run0 : Option (Grid 12) := box18909_11_gram71_run0Rows.map Grid.ofRows
private theorem box18909_11_gram71_run0_eq : (box18909_11_gram70_left.bind (run row18909Orientation.signs 32 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a1956532a891a691a971984021303210a19561959853865321536532a97190514051854150315021213032106395a1956194719321538143549153914391a9719031)) = box18909_11_gram71_run0 := by decide +kernel

private def box18909_11_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram71_run0.bind (run row18909Orientation.signs 18 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a195))).map Grid.toRows)
private def box18909_11_gram71_run32 : Option (Grid 12) := box18909_11_gram71_run32Rows.map Grid.ofRows
private theorem box18909_11_gram71_run32_eq : (box18909_11_gram71_run0.bind (run row18909Orientation.signs 18 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a195)) = box18909_11_gram71_run32 := by decide +kernel

private theorem box18909_11_gram71_run : box18909_11_gram70_left.bind (run row18909Orientation.signs 50 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a1956532a891a691a971984021303210a19561959853865321536532a97190514051854150315021213032106395a1956194719321538143549153914391a9719031) = box18909_11_gram71_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a1956532a891a691a971984021303210a19561959853865321536532a97190514051854150315021213032106395a1956194719321538143549153914391a9719031 box18909_11_gram71_run0_eq (box18909_11_gram71_run32_eq)

def box18909_11_gram71 : Tree 12 := .close 50 0x856086ba85a9a6b8a8b6a8958695986565326032a691321086ba85a9a8b686956395a1956532a891a691a971984021303210a19561959853865321536532a97190514051854150315021213032106395a1956194719321538143549153914391a9719031
private theorem box18909_11_gram71_checked : box18909_11_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram71_run (by decide +kernel)

private def box18909_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram70_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391))).map Grid.toRows)
private def box18909_11_gram72_run0 : Option (Grid 12) := box18909_11_gram72_run0Rows.map Grid.ofRows
private theorem box18909_11_gram72_run0_eq : (box18909_11_gram70_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391)) = box18909_11_gram72_run0 := by decide +kernel

private theorem box18909_11_gram72_run : box18909_11_gram70_right.bind (run row18909Orientation.signs 9 0x312021966195619464539253549153914391) = box18909_11_gram72_run0 :=
  box18909_11_gram72_run0_eq

def box18909_11_gram72 : Tree 12 := .close 9 0x312021966195619464539253549153914391
private theorem box18909_11_gram72_checked : box18909_11_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram72_run (by decide +kernel)

def box18909_11_gram70 : Tree 12 := .split 16 0xa195a971a195a971a195a971a19561526532a9713210a195659321535391a971 1 9 (40254727110801) box18909_11_gram71 box18909_11_gram72
private theorem box18909_11_gram70_checked : box18909_11_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram70_run box18909_11_gram70_left_eq box18909_11_gram70_right_eq box18909_11_gram71_checked box18909_11_gram72_checked

private def box18909_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram69_right.bind (run row18909Orientation.signs 10 0xa195a9716395a195619561526532a971a1956593))).map Grid.toRows)
private def box18909_11_gram73_run0 : Option (Grid 12) := box18909_11_gram73_run0Rows.map Grid.ofRows
private theorem box18909_11_gram73_run0_eq : (box18909_11_gram69_right.bind (run row18909Orientation.signs 10 0xa195a9716395a195619561526532a971a1956593)) = box18909_11_gram73_run0 := by decide +kernel

private theorem box18909_11_gram73_run : box18909_11_gram69_right.bind (run row18909Orientation.signs 10 0xa195a9716395a195619561526532a971a1956593) = box18909_11_gram73_run0 :=
  box18909_11_gram73_run0_eq

private def box18909_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram73_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram73_left : Option (Grid 12) := box18909_11_gram73_leftRows.map Grid.ofRows
private theorem box18909_11_gram73_left_eq : splitChild? row18909Orientation.signs box18909_11_gram73_run0 0 0 1 9 (40254727110801) false = box18909_11_gram73_left := by decide +kernel

private def box18909_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram73_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram73_right : Option (Grid 12) := box18909_11_gram73_rightRows.map Grid.ofRows
private theorem box18909_11_gram73_right_eq : splitChild? row18909Orientation.signs box18909_11_gram73_run0 0 0 1 9 (40254727110801) true = box18909_11_gram73_right := by decide +kernel

private def box18909_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram73_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472653272a17691a2917291a9719251425190514051854150315021213032104296a195619561947193925321538143653274916491549153914391a97192519031))).map Grid.toRows)
private def box18909_11_gram74_run0 : Option (Grid 12) := box18909_11_gram74_run0Rows.map Grid.ofRows
private theorem box18909_11_gram74_run0_eq : (box18909_11_gram73_left.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472653272a17691a2917291a9719251425190514051854150315021213032104296a195619561947193925321538143653274916491549153914391a97192519031)) = box18909_11_gram74_run0 := by decide +kernel

private def box18909_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram74_run0.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472))).map Grid.toRows)
private def box18909_11_gram74_run32 : Option (Grid 12) := box18909_11_gram74_run32Rows.map Grid.ofRows
private theorem box18909_11_gram74_run32_eq : (box18909_11_gram74_run0.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472)) = box18909_11_gram74_run32 := by decide +kernel

private def box18909_11_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram74_run32.bind (run row18909Orientation.signs 7 0x86baa6b8a8b6a895986586536532))).map Grid.toRows)
private def box18909_11_gram74_run64 : Option (Grid 12) := box18909_11_gram74_run64Rows.map Grid.ofRows
private theorem box18909_11_gram74_run64_eq : (box18909_11_gram74_run32.bind (run row18909Orientation.signs 7 0x86baa6b8a8b6a895986586536532)) = box18909_11_gram74_run64 := by decide +kernel

private theorem box18909_11_gram74_run : box18909_11_gram73_left.bind (run row18909Orientation.signs 71 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472653272a17691a2917291a9719251425190514051854150315021213032104296a195619561947193925321538143653274916491549153914391a97192519031) = box18909_11_gram74_run64 :=
  run_from_eq row18909Orientation.signs 32 39 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472653272a17691a2917291a9719251425190514051854150315021213032104296a195619561947193925321538143653274916491549153914391a97192519031 box18909_11_gram74_run0_eq (run_from_eq row18909Orientation.signs 32 7 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472 box18909_11_gram74_run32_eq (box18909_11_gram74_run64_eq))

def box18909_11_gram74 : Tree 12 := .close 71 0x86baa6b8a8b6a895986586536532a691a9718541321086ba85a9a8b66395a1958653215381436172653272a1a891a6917691a9714321438098402130321042966395a19561959853925321536472653272a17691a2917291a9719251425190514051854150315021213032104296a195619561947193925321538143653274916491549153914391a97192519031
private theorem box18909_11_gram74_checked : box18909_11_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram74_run (by decide +kernel)

private def box18909_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram73_right.bind (run row18909Orientation.signs 13 0x9261925121303210219661956194645392535491539143919251))).map Grid.toRows)
private def box18909_11_gram75_run0 : Option (Grid 12) := box18909_11_gram75_run0Rows.map Grid.ofRows
private theorem box18909_11_gram75_run0_eq : (box18909_11_gram73_right.bind (run row18909Orientation.signs 13 0x9261925121303210219661956194645392535491539143919251)) = box18909_11_gram75_run0 := by decide +kernel

private theorem box18909_11_gram75_run : box18909_11_gram73_right.bind (run row18909Orientation.signs 13 0x9261925121303210219661956194645392535491539143919251) = box18909_11_gram75_run0 :=
  box18909_11_gram75_run0_eq

def box18909_11_gram75 : Tree 12 := .close 13 0x9261925121303210219661956194645392535491539143919251
private theorem box18909_11_gram75_checked : box18909_11_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram75_run (by decide +kernel)

def box18909_11_gram73 : Tree 12 := .split 10 0xa195a9716395a195619561526532a971a1956593 1 9 (40254727110801) box18909_11_gram74 box18909_11_gram75
private theorem box18909_11_gram73_checked : box18909_11_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram73_run box18909_11_gram73_left_eq box18909_11_gram73_right_eq box18909_11_gram74_checked box18909_11_gram75_checked

def box18909_11_gram69 : Tree 12 := .split 7 0xa175759163906397759371939031 5 9 (49211745691177) box18909_11_gram70 box18909_11_gram73
private theorem box18909_11_gram69_checked : box18909_11_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram69_run box18909_11_gram69_left_eq box18909_11_gram69_right_eq box18909_11_gram70_checked box18909_11_gram73_checked

private def box18909_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram68_right.bind (run row18909Orientation.signs 15 0x215360522130321092532153905150212130321021532130321021535391))).map Grid.toRows)
private def box18909_11_gram76_run0 : Option (Grid 12) := box18909_11_gram76_run0Rows.map Grid.ofRows
private theorem box18909_11_gram76_run0_eq : (box18909_11_gram68_right.bind (run row18909Orientation.signs 15 0x215360522130321092532153905150212130321021532130321021535391)) = box18909_11_gram76_run0 := by decide +kernel

private theorem box18909_11_gram76_run : box18909_11_gram68_right.bind (run row18909Orientation.signs 15 0x215360522130321092532153905150212130321021532130321021535391) = box18909_11_gram76_run0 :=
  box18909_11_gram76_run0_eq

private def box18909_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram76_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram76_left : Option (Grid 12) := box18909_11_gram76_leftRows.map Grid.ofRows
private theorem box18909_11_gram76_left_eq : splitChild? row18909Orientation.signs box18909_11_gram76_run0 0 0 5 9 (49211745691177) false = box18909_11_gram76_left := by decide +kernel

private def box18909_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram76_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram76_right : Option (Grid 12) := box18909_11_gram76_rightRows.map Grid.ofRows
private theorem box18909_11_gram76_right_eq : splitChild? row18909Orientation.signs box18909_11_gram76_run0 0 0 5 9 (49211745691177) true = box18909_11_gram76_right := by decide +kernel

private def box18909_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram76_left.bind (run row18909Orientation.signs 12 0x215364936395615265326593639263903210925321535391))).map Grid.toRows)
private def box18909_11_gram77_run0 : Option (Grid 12) := box18909_11_gram77_run0Rows.map Grid.ofRows
private theorem box18909_11_gram77_run0_eq : (box18909_11_gram76_left.bind (run row18909Orientation.signs 12 0x215364936395615265326593639263903210925321535391)) = box18909_11_gram77_run0 := by decide +kernel

private theorem box18909_11_gram77_run : box18909_11_gram76_left.bind (run row18909Orientation.signs 12 0x215364936395615265326593639263903210925321535391) = box18909_11_gram77_run0 :=
  box18909_11_gram77_run0_eq

private def box18909_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram77_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram77_left : Option (Grid 12) := box18909_11_gram77_leftRows.map Grid.ofRows
private theorem box18909_11_gram77_left_eq : splitChild? row18909Orientation.signs box18909_11_gram77_run0 0 0 1 9 (40254727110801) false = box18909_11_gram77_left := by decide +kernel

private def box18909_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram77_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram77_right : Option (Grid 12) := box18909_11_gram77_rightRows.map Grid.ofRows
private theorem box18909_11_gram77_right_eq : splitChild? row18909Orientation.signs box18909_11_gram77_run0 0 0 1 9 (40254727110801) true = box18909_11_gram77_right := by decide +kernel

private def box18909_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram77_left.bind (run row18909Orientation.signs 32 0x9862983292519231823121303210829698538653215385438143543292314321438021303210429664952153639264726532769174917291925142514051854192312130321072964296619471939253215381435491539121303210))).map Grid.toRows)
private def box18909_11_gram78_run0 : Option (Grid 12) := box18909_11_gram78_run0Rows.map Grid.ofRows
private theorem box18909_11_gram78_run0_eq : (box18909_11_gram77_left.bind (run row18909Orientation.signs 32 0x9862983292519231823121303210829698538653215385438143543292314321438021303210429664952153639264726532769174917291925142514051854192312130321072964296619471939253215381435491539121303210)) = box18909_11_gram78_run0 := by decide +kernel

private def box18909_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram78_run0.bind (run row18909Orientation.signs 14 0x98629832925192318231213032108296985386532153854381435432))).map Grid.toRows)
private def box18909_11_gram78_run32 : Option (Grid 12) := box18909_11_gram78_run32Rows.map Grid.ofRows
private theorem box18909_11_gram78_run32_eq : (box18909_11_gram78_run0.bind (run row18909Orientation.signs 14 0x98629832925192318231213032108296985386532153854381435432)) = box18909_11_gram78_run32 := by decide +kernel

private theorem box18909_11_gram78_run : box18909_11_gram77_left.bind (run row18909Orientation.signs 46 0x9862983292519231823121303210829698538653215385438143543292314321438021303210429664952153639264726532769174917291925142514051854192312130321072964296619471939253215381435491539121303210) = box18909_11_gram78_run32 :=
  run_from_eq row18909Orientation.signs 32 14 0x9862983292519231823121303210829698538653215385438143543292314321438021303210429664952153639264726532769174917291925142514051854192312130321072964296619471939253215381435491539121303210 box18909_11_gram78_run0_eq (box18909_11_gram78_run32_eq)

def box18909_11_gram78 : Tree 12 := .close 46 0x9862983292519231823121303210829698538653215385438143543292314321438021303210429664952153639264726532769174917291925142514051854192312130321072964296619471939253215381435491539121303210
private theorem box18909_11_gram78_checked : box18909_11_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram78_run (by decide +kernel)

private def box18909_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram77_right.bind (run row18909Orientation.signs 11 0x21966195619464539253653254915391439121303210))).map Grid.toRows)
private def box18909_11_gram79_run0 : Option (Grid 12) := box18909_11_gram79_run0Rows.map Grid.ofRows
private theorem box18909_11_gram79_run0_eq : (box18909_11_gram77_right.bind (run row18909Orientation.signs 11 0x21966195619464539253653254915391439121303210)) = box18909_11_gram79_run0 := by decide +kernel

private theorem box18909_11_gram79_run : box18909_11_gram77_right.bind (run row18909Orientation.signs 11 0x21966195619464539253653254915391439121303210) = box18909_11_gram79_run0 :=
  box18909_11_gram79_run0_eq

def box18909_11_gram79 : Tree 12 := .close 11 0x21966195619464539253653254915391439121303210
private theorem box18909_11_gram79_checked : box18909_11_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram79_run (by decide +kernel)

def box18909_11_gram77 : Tree 12 := .split 12 0x215364936395615265326593639263903210925321535391 1 9 (40254727110801) box18909_11_gram78 box18909_11_gram79
private theorem box18909_11_gram77_checked : box18909_11_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram77_run box18909_11_gram77_left_eq box18909_11_gram77_right_eq box18909_11_gram78_checked box18909_11_gram79_checked

private def box18909_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram76_right.bind (run row18909Orientation.signs 22 0x2153617221303210639521536192615265329251213032106593925321536392539172919251639021303210))).map Grid.toRows)
private def box18909_11_gram80_run0 : Option (Grid 12) := box18909_11_gram80_run0Rows.map Grid.ofRows
private theorem box18909_11_gram80_run0_eq : (box18909_11_gram76_right.bind (run row18909Orientation.signs 22 0x2153617221303210639521536192615265329251213032106593925321536392539172919251639021303210)) = box18909_11_gram80_run0 := by decide +kernel

private theorem box18909_11_gram80_run : box18909_11_gram76_right.bind (run row18909Orientation.signs 22 0x2153617221303210639521536192615265329251213032106593925321536392539172919251639021303210) = box18909_11_gram80_run0 :=
  box18909_11_gram80_run0_eq

private def box18909_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram80_run0 0 0 1 9 (40254727110801) false).map Grid.toRows)
private def box18909_11_gram80_left : Option (Grid 12) := box18909_11_gram80_leftRows.map Grid.ofRows
private theorem box18909_11_gram80_left_eq : splitChild? row18909Orientation.signs box18909_11_gram80_run0 0 0 1 9 (40254727110801) false = box18909_11_gram80_left := by decide +kernel

private def box18909_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram80_run0 0 0 1 9 (40254727110801) true).map Grid.toRows)
private def box18909_11_gram80_right : Option (Grid 12) := box18909_11_gram80_rightRows.map Grid.ofRows
private theorem box18909_11_gram80_right_eq : splitChild? row18909Orientation.signs box18909_11_gram80_run0 0 0 1 9 (40254727110801) true = box18909_11_gram80_right := by decide +kernel

private def box18909_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram80_left.bind (run row18909Orientation.signs 23 0x61838653854381436392619253913291925185419231432121303210429661942193649154919251923121303210))).map Grid.toRows)
private def box18909_11_gram81_run0 : Option (Grid 12) := box18909_11_gram81_run0Rows.map Grid.ofRows
private theorem box18909_11_gram81_run0_eq : (box18909_11_gram80_left.bind (run row18909Orientation.signs 23 0x61838653854381436392619253913291925185419231432121303210429661942193649154919251923121303210)) = box18909_11_gram81_run0 := by decide +kernel

private theorem box18909_11_gram81_run : box18909_11_gram80_left.bind (run row18909Orientation.signs 23 0x61838653854381436392619253913291925185419231432121303210429661942193649154919251923121303210) = box18909_11_gram81_run0 :=
  box18909_11_gram81_run0_eq

def box18909_11_gram81 : Tree 12 := .close 23 0x61838653854381436392619253913291925185419231432121303210429661942193649154919251923121303210
private theorem box18909_11_gram81_checked : box18909_11_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram81_run (by decide +kernel)

private def box18909_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram80_right.bind (run row18909Orientation.signs 10 0x2196619464539253653254915391925121303210))).map Grid.toRows)
private def box18909_11_gram82_run0 : Option (Grid 12) := box18909_11_gram82_run0Rows.map Grid.ofRows
private theorem box18909_11_gram82_run0_eq : (box18909_11_gram80_right.bind (run row18909Orientation.signs 10 0x2196619464539253653254915391925121303210)) = box18909_11_gram82_run0 := by decide +kernel

private theorem box18909_11_gram82_run : box18909_11_gram80_right.bind (run row18909Orientation.signs 10 0x2196619464539253653254915391925121303210) = box18909_11_gram82_run0 :=
  box18909_11_gram82_run0_eq

def box18909_11_gram82 : Tree 12 := .close 10 0x2196619464539253653254915391925121303210
private theorem box18909_11_gram82_checked : box18909_11_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram82_run (by decide +kernel)

def box18909_11_gram80 : Tree 12 := .split 22 0x2153617221303210639521536192615265329251213032106593925321536392539172919251639021303210 1 9 (40254727110801) box18909_11_gram81 box18909_11_gram82
private theorem box18909_11_gram80_checked : box18909_11_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram80_run box18909_11_gram80_left_eq box18909_11_gram80_right_eq box18909_11_gram81_checked box18909_11_gram82_checked

def box18909_11_gram76 : Tree 12 := .split 15 0x215360522130321092532153905150212130321021532130321021535391 5 9 (49211745691177) box18909_11_gram77 box18909_11_gram80
private theorem box18909_11_gram76_checked : box18909_11_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram76_run box18909_11_gram76_left_eq box18909_11_gram76_right_eq box18909_11_gram77_checked box18909_11_gram80_checked

def box18909_11_gram68 : Tree 12 := .split 2 0x43919051 3 9 (-82239524980711) box18909_11_gram69 box18909_11_gram76
private theorem box18909_11_gram68_checked : box18909_11_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram68_run box18909_11_gram68_left_eq box18909_11_gram68_right_eq box18909_11_gram69_checked box18909_11_gram76_checked

private def box18909_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram67_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_11_gram83_run0 : Option (Grid 12) := box18909_11_gram83_run0Rows.map Grid.ofRows
private theorem box18909_11_gram83_run0_eq : (box18909_11_gram67_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_11_gram83_run0 := by decide +kernel

private theorem box18909_11_gram83_run : box18909_11_gram67_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_11_gram83_run0 :=
  box18909_11_gram83_run0_eq

private def box18909_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram83_run0 0 0 3 9 (-82239524980711) false).map Grid.toRows)
private def box18909_11_gram83_left : Option (Grid 12) := box18909_11_gram83_leftRows.map Grid.ofRows
private theorem box18909_11_gram83_left_eq : splitChild? row18909Orientation.signs box18909_11_gram83_run0 0 0 3 9 (-82239524980711) false = box18909_11_gram83_left := by decide +kernel

private def box18909_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram83_run0 0 0 3 9 (-82239524980711) true).map Grid.toRows)
private def box18909_11_gram83_right : Option (Grid 12) := box18909_11_gram83_rightRows.map Grid.ofRows
private theorem box18909_11_gram83_right_eq : splitChild? row18909Orientation.signs box18909_11_gram83_run0 0 0 3 9 (-82239524980711) true = box18909_11_gram83_right := by decide +kernel

private def box18909_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram83_left.bind (run row18909Orientation.signs 20 0x31202196619591656194926364539253615265326391639561946453653263976593539143916390))).map Grid.toRows)
private def box18909_11_gram84_run0 : Option (Grid 12) := box18909_11_gram84_run0Rows.map Grid.ofRows
private theorem box18909_11_gram84_run0_eq : (box18909_11_gram83_left.bind (run row18909Orientation.signs 20 0x31202196619591656194926364539253615265326391639561946453653263976593539143916390)) = box18909_11_gram84_run0 := by decide +kernel

private theorem box18909_11_gram84_run : box18909_11_gram83_left.bind (run row18909Orientation.signs 20 0x31202196619591656194926364539253615265326391639561946453653263976593539143916390) = box18909_11_gram84_run0 :=
  box18909_11_gram84_run0_eq

def box18909_11_gram84 : Tree 12 := .close 20 0x31202196619591656194926364539253615265326391639561946453653263976593539143916390
private theorem box18909_11_gram84_checked : box18909_11_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram84_run (by decide +kernel)

private def box18909_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram83_right.bind (run row18909Orientation.signs 2 0x53914391))).map Grid.toRows)
private def box18909_11_gram85_run0 : Option (Grid 12) := box18909_11_gram85_run0Rows.map Grid.ofRows
private theorem box18909_11_gram85_run0_eq : (box18909_11_gram83_right.bind (run row18909Orientation.signs 2 0x53914391)) = box18909_11_gram85_run0 := by decide +kernel

private theorem box18909_11_gram85_run : box18909_11_gram83_right.bind (run row18909Orientation.signs 2 0x53914391) = box18909_11_gram85_run0 :=
  box18909_11_gram85_run0_eq

private def box18909_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram85_run0 0 0 5 9 (49211745691177) false).map Grid.toRows)
private def box18909_11_gram85_left : Option (Grid 12) := box18909_11_gram85_leftRows.map Grid.ofRows
private theorem box18909_11_gram85_left_eq : splitChild? row18909Orientation.signs box18909_11_gram85_run0 0 0 5 9 (49211745691177) false = box18909_11_gram85_left := by decide +kernel

private def box18909_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram85_run0 0 0 5 9 (49211745691177) true).map Grid.toRows)
private def box18909_11_gram85_right : Option (Grid 12) := box18909_11_gram85_rightRows.map Grid.ofRows
private theorem box18909_11_gram85_right_eq : splitChild? row18909Orientation.signs box18909_11_gram85_run0 0 0 5 9 (49211745691177) true = box18909_11_gram85_right := by decide +kernel

private def box18909_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram85_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653263916194659364936392639092536052905150315391))).map Grid.toRows)
private def box18909_11_gram86_run0 : Option (Grid 12) := box18909_11_gram86_run0Rows.map Grid.ofRows
private theorem box18909_11_gram86_run0_eq : (box18909_11_gram85_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653263916194659364936392639092536052905150315391)) = box18909_11_gram86_run0 := by decide +kernel

private theorem box18909_11_gram86_run : box18909_11_gram85_left.bind (run row18909Orientation.signs 18 0x312021966195619464536152653263916194659364936392639092536052905150315391) = box18909_11_gram86_run0 :=
  box18909_11_gram86_run0_eq

def box18909_11_gram86 : Tree 12 := .close 18 0x312021966195619464536152653263916194659364936392639092536052905150315391
private theorem box18909_11_gram86_checked : box18909_11_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram86_run (by decide +kernel)

private def box18909_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram85_right.bind (run row18909Orientation.signs 4 0x6390609292539051))).map Grid.toRows)
private def box18909_11_gram87_run0 : Option (Grid 12) := box18909_11_gram87_run0Rows.map Grid.ofRows
private theorem box18909_11_gram87_run0_eq : (box18909_11_gram85_right.bind (run row18909Orientation.signs 4 0x6390609292539051)) = box18909_11_gram87_run0 := by decide +kernel

private theorem box18909_11_gram87_run : box18909_11_gram85_right.bind (run row18909Orientation.signs 4 0x6390609292539051) = box18909_11_gram87_run0 :=
  box18909_11_gram87_run0_eq

private def box18909_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram87_run0 0 0 1 9 (69772240522209) false).map Grid.toRows)
private def box18909_11_gram87_left : Option (Grid 12) := box18909_11_gram87_leftRows.map Grid.ofRows
private theorem box18909_11_gram87_left_eq : splitChild? row18909Orientation.signs box18909_11_gram87_run0 0 0 1 9 (69772240522209) false = box18909_11_gram87_left := by decide +kernel

private def box18909_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram87_run0 0 0 1 9 (69772240522209) true).map Grid.toRows)
private def box18909_11_gram87_right : Option (Grid 12) := box18909_11_gram87_rightRows.map Grid.ofRows
private theorem box18909_11_gram87_right_eq : splitChild? row18909Orientation.signs box18909_11_gram87_run0 0 0 1 9 (69772240522209) true = box18909_11_gram87_right := by decide +kernel

private def box18909_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram87_left.bind (run row18909Orientation.signs 21 0x312021966195619464539253639261526532639163903210619465936493925321535491539143919031))).map Grid.toRows)
private def box18909_11_gram88_run0 : Option (Grid 12) := box18909_11_gram88_run0Rows.map Grid.ofRows
private theorem box18909_11_gram88_run0_eq : (box18909_11_gram87_left.bind (run row18909Orientation.signs 21 0x312021966195619464539253639261526532639163903210619465936493925321535491539143919031)) = box18909_11_gram88_run0 := by decide +kernel

private theorem box18909_11_gram88_run : box18909_11_gram87_left.bind (run row18909Orientation.signs 21 0x312021966195619464539253639261526532639163903210619465936493925321535491539143919031) = box18909_11_gram88_run0 :=
  box18909_11_gram88_run0_eq

def box18909_11_gram88 : Tree 12 := .close 21 0x312021966195619464539253639261526532639163903210619465936493925321535491539143919031
private theorem box18909_11_gram88_checked : box18909_11_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram87_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram88_run (by decide +kernel)

private def box18909_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram87_right.bind (run row18909Orientation.signs 20 0x21966195216565946194645361526532639163903210619465936493215360925491539143919051))).map Grid.toRows)
private def box18909_11_gram89_run0 : Option (Grid 12) := box18909_11_gram89_run0Rows.map Grid.ofRows
private theorem box18909_11_gram89_run0_eq : (box18909_11_gram87_right.bind (run row18909Orientation.signs 20 0x21966195216565946194645361526532639163903210619465936493215360925491539143919051)) = box18909_11_gram89_run0 := by decide +kernel

private theorem box18909_11_gram89_run : box18909_11_gram87_right.bind (run row18909Orientation.signs 20 0x21966195216565946194645361526532639163903210619465936493215360925491539143919051) = box18909_11_gram89_run0 :=
  box18909_11_gram89_run0_eq

def box18909_11_gram89 : Tree 12 := .close 20 0x21966195216565946194645361526532639163903210619465936493215360925491539143919051
private theorem box18909_11_gram89_checked : box18909_11_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram87_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram89_run (by decide +kernel)

def box18909_11_gram87 : Tree 12 := .split 4 0x6390609292539051 1 9 (69772240522209) box18909_11_gram88 box18909_11_gram89
private theorem box18909_11_gram87_checked : box18909_11_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram87_run box18909_11_gram87_left_eq box18909_11_gram87_right_eq box18909_11_gram88_checked box18909_11_gram89_checked

def box18909_11_gram85 : Tree 12 := .split 2 0x53914391 5 9 (49211745691177) box18909_11_gram86 box18909_11_gram87
private theorem box18909_11_gram85_checked : box18909_11_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram85_run box18909_11_gram85_left_eq box18909_11_gram85_right_eq box18909_11_gram86_checked box18909_11_gram87_checked

def box18909_11_gram83 : Tree 12 := .split 3 0x435154919051 3 9 (-82239524980711) box18909_11_gram84 box18909_11_gram85
private theorem box18909_11_gram83_checked : box18909_11_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram83_run box18909_11_gram83_left_eq box18909_11_gram83_right_eq box18909_11_gram84_checked box18909_11_gram85_checked

def box18909_11_gram67 : Tree 12 := .split 0 0x0 1 9 (55013483816505) box18909_11_gram68 box18909_11_gram83
theorem box18909_11_gram67_checked : box18909_11_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram67_run box18909_11_gram67_left_eq box18909_11_gram67_right_eq box18909_11_gram68_checked box18909_11_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
