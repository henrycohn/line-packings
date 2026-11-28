module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1962_left.bind (run row27686Orientation.signs 19 0x7031502121303210703252312130321082732130321082302130a27391734371327197318731))).map Grid.toRows)
private def box27686_22_gram1963_run0 : Option (Grid 12) := box27686_22_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1963_run0_eq : (box27686_22_gram1962_left.bind (run row27686Orientation.signs 19 0x7031502121303210703252312130321082732130321082302130a27391734371327197318731)) = box27686_22_gram1963_run0 := by decide +kernel

private theorem box27686_22_gram1963_run : box27686_22_gram1962_left.bind (run row27686Orientation.signs 19 0x7031502121303210703252312130321082732130321082302130a27391734371327197318731) = box27686_22_gram1963_run0 :=
  box27686_22_gram1963_run0_eq

private def box27686_22_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1963_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram1963_left : Option (Grid 12) := box27686_22_gram1963_leftRows.map Grid.ofRows
private theorem box27686_22_gram1963_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1963_run0 0 0 1 10 (93948630028776) false = box27686_22_gram1963_left := by decide +kernel

private def box27686_22_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1963_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram1963_right : Option (Grid 12) := box27686_22_gram1963_rightRows.map Grid.ofRows
private theorem box27686_22_gram1963_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1963_run0 0 0 1 10 (93948630028776) true = box27686_22_gram1963_right := by decide +kernel

private def box27686_22_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1963_left.bind (run row27686Orientation.signs 22 0x8410409884a781a7a487804387a184a1a471437187318490984071a884a781a78493807387a282a1a471a271))).map Grid.toRows)
private def box27686_22_gram1964_run0 : Option (Grid 12) := box27686_22_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1964_run0_eq : (box27686_22_gram1963_left.bind (run row27686Orientation.signs 22 0x8410409884a781a7a487804387a184a1a471437187318490984071a884a781a78493807387a282a1a471a271)) = box27686_22_gram1964_run0 := by decide +kernel

private theorem box27686_22_gram1964_run : box27686_22_gram1963_left.bind (run row27686Orientation.signs 22 0x8410409884a781a7a487804387a184a1a471437187318490984071a884a781a78493807387a282a1a471a271) = box27686_22_gram1964_run0 :=
  box27686_22_gram1964_run0_eq

def box27686_22_gram1964 : Tree 12 := .close 22 0x8410409884a781a7a487804387a184a1a471437187318490984071a884a781a78493807387a282a1a471a271
private theorem box27686_22_gram1964_checked : box27686_22_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1963_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1964_run (by decide +kernel)

private def box27686_22_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1963_right.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321615275a152a1a471a271a051))).map Grid.toRows)
private def box27686_22_gram1965_run0 : Option (Grid 12) := box27686_22_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1965_run0_eq : (box27686_22_gram1963_right.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321615275a152a1a471a271a051)) = box27686_22_gram1965_run0 := by decide +kernel

private theorem box27686_22_gram1965_run : box27686_22_gram1963_right.bind (run row27686Orientation.signs 25 0x61a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321615275a152a1a471a271a051) = box27686_22_gram1965_run0 :=
  box27686_22_gram1965_run0_eq

private def box27686_22_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1965_run0 0 0 3 7 (132457234767168) false).map Grid.toRows)
private def box27686_22_gram1965_left : Option (Grid 12) := box27686_22_gram1965_leftRows.map Grid.ofRows
private theorem box27686_22_gram1965_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1965_run0 0 0 3 7 (132457234767168) false = box27686_22_gram1965_left := by decide +kernel

private def box27686_22_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1965_run0 0 0 3 7 (132457234767168) true).map Grid.toRows)
private def box27686_22_gram1965_right : Option (Grid 12) := box27686_22_gram1965_rightRows.map Grid.ofRows
private theorem box27686_22_gram1965_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1965_run0 0 0 3 7 (132457234767168) true = box27686_22_gram1965_right := by decide +kernel

private def box27686_22_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1965_left.bind (run row27686Orientation.signs 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621))).map Grid.toRows)
private def box27686_22_gram1966_run0 : Option (Grid 12) := box27686_22_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1966_run0_eq : (box27686_22_gram1965_left.bind (run row27686Orientation.signs 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621)) = box27686_22_gram1966_run0 := by decide +kernel

private theorem box27686_22_gram1966_run : box27686_22_gram1965_left.bind (run row27686Orientation.signs 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621) = box27686_22_gram1966_run0 :=
  box27686_22_gram1966_run0_eq

def box27686_22_gram1966 : Tree 12 := .close 24 0xa172a281826186b996b898b696718621762198a0a980983061a5807387a282a1a62182a0a94061a5a07380737031a621
private theorem box27686_22_gram1966_checked : box27686_22_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1965_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1966_run (by decide +kernel)

private def box27686_22_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1965_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_22_gram1967_run0 : Option (Grid 12) := box27686_22_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1967_run0_eq : (box27686_22_gram1965_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_22_gram1967_run0 := by decide +kernel

private theorem box27686_22_gram1967_run : box27686_22_gram1965_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_22_gram1967_run0 :=
  box27686_22_gram1967_run0_eq

def box27686_22_gram1967 : Tree 12 := .close 2 0xa1757531
private theorem box27686_22_gram1967_checked : box27686_22_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1965_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1967_run (by decide +kernel)

def box27686_22_gram1965 : Tree 12 := .split 25 0x61a5a62161a5a62161a5a62161a5a62161a54031a62161a54351a62161a55471a941a621a321615275a152a1a471a271a051 3 7 (132457234767168) box27686_22_gram1966 box27686_22_gram1967
private theorem box27686_22_gram1965_checked : box27686_22_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1963_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1965_run box27686_22_gram1965_left_eq box27686_22_gram1965_right_eq box27686_22_gram1966_checked box27686_22_gram1967_checked

def box27686_22_gram1963 : Tree 12 := .split 19 0x7031502121303210703252312130321082732130321082302130a27391734371327197318731 1 10 (93948630028776) box27686_22_gram1964 box27686_22_gram1965
theorem box27686_22_gram1963_checked : box27686_22_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1962_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1963_run box27686_22_gram1963_left_eq box27686_22_gram1963_right_eq box27686_22_gram1964_checked box27686_22_gram1965_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
