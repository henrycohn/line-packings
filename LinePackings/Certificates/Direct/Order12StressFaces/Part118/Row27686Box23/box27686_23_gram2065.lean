module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2064_left.bind (run row27686Orientation.signs 24 0x73216021502121303210703252a1a271213032108273213032102130321082302130a273917343713271973187317031))).map Grid.toRows)
private def box27686_23_gram2065_run0 : Option (Grid 12) := box27686_23_gram2065_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2065_run0_eq : (box27686_23_gram2064_left.bind (run row27686Orientation.signs 24 0x73216021502121303210703252a1a271213032108273213032102130321082302130a273917343713271973187317031)) = box27686_23_gram2065_run0 := by decide +kernel

private theorem box27686_23_gram2065_run : box27686_23_gram2064_left.bind (run row27686Orientation.signs 24 0x73216021502121303210703252a1a271213032108273213032102130321082302130a273917343713271973187317031) = box27686_23_gram2065_run0 :=
  box27686_23_gram2065_run0_eq

private def box27686_23_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2065_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram2065_left : Option (Grid 12) := box27686_23_gram2065_leftRows.map Grid.ofRows
private theorem box27686_23_gram2065_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2065_run0 0 0 1 10 (94359057447178) false = box27686_23_gram2065_left := by decide +kernel

private def box27686_23_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2065_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram2065_right : Option (Grid 12) := box27686_23_gram2065_rightRows.map Grid.ofRows
private theorem box27686_23_gram2065_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2065_run0 0 0 1 10 (94359057447178) true = box27686_23_gram2065_right := by decide +kernel

private def box27686_23_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2065_left.bind (run row27686Orientation.signs 20 0x8410409884a781a7a487807387a1a47187318490984071a884a781a78493807387a282a1a471a271))).map Grid.toRows)
private def box27686_23_gram2066_run0 : Option (Grid 12) := box27686_23_gram2066_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2066_run0_eq : (box27686_23_gram2065_left.bind (run row27686Orientation.signs 20 0x8410409884a781a7a487807387a1a47187318490984071a884a781a78493807387a282a1a471a271)) = box27686_23_gram2066_run0 := by decide +kernel

private theorem box27686_23_gram2066_run : box27686_23_gram2065_left.bind (run row27686Orientation.signs 20 0x8410409884a781a7a487807387a1a47187318490984071a884a781a78493807387a282a1a471a271) = box27686_23_gram2066_run0 :=
  box27686_23_gram2066_run0_eq

def box27686_23_gram2066 : Tree 12 := .close 20 0x8410409884a781a7a487807387a1a47187318490984071a884a781a78493807387a282a1a471a271
private theorem box27686_23_gram2066_checked : box27686_23_gram2066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2065_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2066_run (by decide +kernel)

private def box27686_23_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2065_right.bind (run row27686Orientation.signs 29 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321613275a1a471a271a0516320))).map Grid.toRows)
private def box27686_23_gram2067_run0 : Option (Grid 12) := box27686_23_gram2067_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2067_run0_eq : (box27686_23_gram2065_right.bind (run row27686Orientation.signs 29 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321613275a1a471a271a0516320)) = box27686_23_gram2067_run0 := by decide +kernel

private theorem box27686_23_gram2067_run : box27686_23_gram2065_right.bind (run row27686Orientation.signs 29 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321613275a1a471a271a0516320) = box27686_23_gram2067_run0 :=
  box27686_23_gram2067_run0_eq

private def box27686_23_gram2067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2067_run0 0 0 3 7 (131911719250858) false).map Grid.toRows)
private def box27686_23_gram2067_left : Option (Grid 12) := box27686_23_gram2067_leftRows.map Grid.ofRows
private theorem box27686_23_gram2067_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2067_run0 0 0 3 7 (131911719250858) false = box27686_23_gram2067_left := by decide +kernel

private def box27686_23_gram2067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2067_run0 0 0 3 7 (131911719250858) true).map Grid.toRows)
private def box27686_23_gram2067_right : Option (Grid 12) := box27686_23_gram2067_rightRows.map Grid.ofRows
private theorem box27686_23_gram2067_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2067_run0 0 0 3 7 (131911719250858) true = box27686_23_gram2067_right := by decide +kernel

private def box27686_23_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2067_left.bind (run row27686Orientation.signs 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621))).map Grid.toRows)
private def box27686_23_gram2068_run0 : Option (Grid 12) := box27686_23_gram2068_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2068_run0_eq : (box27686_23_gram2067_left.bind (run row27686Orientation.signs 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621)) = box27686_23_gram2068_run0 := by decide +kernel

private theorem box27686_23_gram2068_run : box27686_23_gram2067_left.bind (run row27686Orientation.signs 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621) = box27686_23_gram2068_run0 :=
  box27686_23_gram2068_run0_eq

def box27686_23_gram2068 : Tree 12 := .close 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621
private theorem box27686_23_gram2068_checked : box27686_23_gram2068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2067_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2068_run (by decide +kernel)

private def box27686_23_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2067_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_23_gram2069_run0 : Option (Grid 12) := box27686_23_gram2069_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2069_run0_eq : (box27686_23_gram2067_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_23_gram2069_run0 := by decide +kernel

private theorem box27686_23_gram2069_run : box27686_23_gram2067_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_23_gram2069_run0 :=
  box27686_23_gram2069_run0_eq

def box27686_23_gram2069 : Tree 12 := .close 2 0xa1757531
private theorem box27686_23_gram2069_checked : box27686_23_gram2069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2067_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2069_run (by decide +kernel)

def box27686_23_gram2067 : Tree 12 := .split 29 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321613275a1a471a271a0516320 3 7 (131911719250858) box27686_23_gram2068 box27686_23_gram2069
private theorem box27686_23_gram2067_checked : box27686_23_gram2067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2065_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2067_run box27686_23_gram2067_left_eq box27686_23_gram2067_right_eq box27686_23_gram2068_checked box27686_23_gram2069_checked

def box27686_23_gram2065 : Tree 12 := .split 24 0x73216021502121303210703252a1a271213032108273213032102130321082302130a273917343713271973187317031 1 10 (94359057447178) box27686_23_gram2066 box27686_23_gram2067
theorem box27686_23_gram2065_checked : box27686_23_gram2065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2064_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2065_run box27686_23_gram2065_left_eq box27686_23_gram2065_right_eq box27686_23_gram2066_checked box27686_23_gram2067_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
