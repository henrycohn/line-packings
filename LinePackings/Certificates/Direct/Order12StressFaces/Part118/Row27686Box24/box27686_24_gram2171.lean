module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2170_left.bind (run row27686Orientation.signs 29 0x602150212130321021303210703252a1a271703173212130321082732130321021303210213032109731843182302130a2739173437132718731))).map Grid.toRows)
private def box27686_24_gram2171_run0 : Option (Grid 12) := box27686_24_gram2171_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2171_run0_eq : (box27686_24_gram2170_left.bind (run row27686Orientation.signs 29 0x602150212130321021303210703252a1a271703173212130321082732130321021303210213032109731843182302130a2739173437132718731)) = box27686_24_gram2171_run0 := by decide +kernel

private theorem box27686_24_gram2171_run : box27686_24_gram2170_left.bind (run row27686Orientation.signs 29 0x602150212130321021303210703252a1a271703173212130321082732130321021303210213032109731843182302130a2739173437132718731) = box27686_24_gram2171_run0 :=
  box27686_24_gram2171_run0_eq

private def box27686_24_gram2171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2171_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram2171_left : Option (Grid 12) := box27686_24_gram2171_leftRows.map Grid.ofRows
private theorem box27686_24_gram2171_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2171_run0 0 0 1 10 (94769787918475) false = box27686_24_gram2171_left := by decide +kernel

private def box27686_24_gram2171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2171_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram2171_right : Option (Grid 12) := box27686_24_gram2171_rightRows.map Grid.ofRows
private theorem box27686_24_gram2171_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2171_run0 0 0 1 10 (94769787918475) true = box27686_24_gram2171_right := by decide +kernel

private def box27686_24_gram2172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2171_left.bind (run row27686Orientation.signs 29 0x87a187418490984071a884a781a7a487a18771838173807387a14081a47184718731703173218490984071a884a781a7807387a282a1a471a271))).map Grid.toRows)
private def box27686_24_gram2172_run0 : Option (Grid 12) := box27686_24_gram2172_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2172_run0_eq : (box27686_24_gram2171_left.bind (run row27686Orientation.signs 29 0x87a187418490984071a884a781a7a487a18771838173807387a14081a47184718731703173218490984071a884a781a7807387a282a1a471a271)) = box27686_24_gram2172_run0 := by decide +kernel

private theorem box27686_24_gram2172_run : box27686_24_gram2171_left.bind (run row27686Orientation.signs 29 0x87a187418490984071a884a781a7a487a18771838173807387a14081a47184718731703173218490984071a884a781a7807387a282a1a471a271) = box27686_24_gram2172_run0 :=
  box27686_24_gram2172_run0_eq

def box27686_24_gram2172 : Tree 12 := .close 29 0x87a187418490984071a884a781a7a487a18771838173807387a14081a47184718731703173218490984071a884a781a7807387a282a1a471a271
private theorem box27686_24_gram2172_checked : box27686_24_gram2172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2171_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2172_run (by decide +kernel)

private def box27686_24_gram2173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2171_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a543515471a941a621a32184a7613275a1a471a271a0516320))).map Grid.toRows)
private def box27686_24_gram2173_run0 : Option (Grid 12) := box27686_24_gram2173_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2173_run0_eq : (box27686_24_gram2171_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a543515471a941a621a32184a7613275a1a471a271a0516320)) = box27686_24_gram2173_run0 := by decide +kernel

private theorem box27686_24_gram2173_run : box27686_24_gram2171_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a543515471a941a621a32184a7613275a1a471a271a0516320) = box27686_24_gram2173_run0 :=
  box27686_24_gram2173_run0_eq

private def box27686_24_gram2173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2173_run0 0 0 3 7 (131819359616982) false).map Grid.toRows)
private def box27686_24_gram2173_left : Option (Grid 12) := box27686_24_gram2173_leftRows.map Grid.ofRows
private theorem box27686_24_gram2173_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2173_run0 0 0 3 7 (131819359616982) false = box27686_24_gram2173_left := by decide +kernel

private def box27686_24_gram2173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2173_run0 0 0 3 7 (131819359616982) true).map Grid.toRows)
private def box27686_24_gram2173_right : Option (Grid 12) := box27686_24_gram2173_rightRows.map Grid.ofRows
private theorem box27686_24_gram2173_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2173_run0 0 0 3 7 (131819359616982) true = box27686_24_gram2173_right := by decide +kernel

private def box27686_24_gram2174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2173_left.bind (run row27686Orientation.signs 27 0xa382a372a281826186b996b898b696718621762198a0a980984061a5807387a282a1a62184a082a08490a94061a5a07380737031a621))).map Grid.toRows)
private def box27686_24_gram2174_run0 : Option (Grid 12) := box27686_24_gram2174_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2174_run0_eq : (box27686_24_gram2173_left.bind (run row27686Orientation.signs 27 0xa382a372a281826186b996b898b696718621762198a0a980984061a5807387a282a1a62184a082a08490a94061a5a07380737031a621)) = box27686_24_gram2174_run0 := by decide +kernel

private theorem box27686_24_gram2174_run : box27686_24_gram2173_left.bind (run row27686Orientation.signs 27 0xa382a372a281826186b996b898b696718621762198a0a980984061a5807387a282a1a62184a082a08490a94061a5a07380737031a621) = box27686_24_gram2174_run0 :=
  box27686_24_gram2174_run0_eq

def box27686_24_gram2174 : Tree 12 := .close 27 0xa382a372a281826186b996b898b696718621762198a0a980984061a5807387a282a1a62184a082a08490a94061a5a07380737031a621
private theorem box27686_24_gram2174_checked : box27686_24_gram2174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2173_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2174_run (by decide +kernel)

private def box27686_24_gram2175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2173_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_24_gram2175_run0 : Option (Grid 12) := box27686_24_gram2175_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2175_run0_eq : (box27686_24_gram2173_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_24_gram2175_run0 := by decide +kernel

private theorem box27686_24_gram2175_run : box27686_24_gram2173_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_24_gram2175_run0 :=
  box27686_24_gram2175_run0_eq

def box27686_24_gram2175 : Tree 12 := .close 2 0xa1757531
private theorem box27686_24_gram2175_checked : box27686_24_gram2175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2173_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2175_run (by decide +kernel)

def box27686_24_gram2173 : Tree 12 := .split 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a543515471a941a621a32184a7613275a1a471a271a0516320 3 7 (131819359616982) box27686_24_gram2174 box27686_24_gram2175
private theorem box27686_24_gram2173_checked : box27686_24_gram2173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2171_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2173_run box27686_24_gram2173_left_eq box27686_24_gram2173_right_eq box27686_24_gram2174_checked box27686_24_gram2175_checked

def box27686_24_gram2171 : Tree 12 := .split 29 0x602150212130321021303210703252a1a271703173212130321082732130321021303210213032109731843182302130a2739173437132718731 1 10 (94769787918475) box27686_24_gram2172 box27686_24_gram2173
theorem box27686_24_gram2171_checked : box27686_24_gram2171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2170_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2171_run box27686_24_gram2171_left_eq box27686_24_gram2171_right_eq box27686_24_gram2172_checked box27686_24_gram2173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
