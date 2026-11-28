module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2308_left.bind (run row27686Orientation.signs 20 0x602150213210827321303210703252a1a27121303210823021303210a27391732173327197318731))).map Grid.toRows)
private def box27686_25_gram2309_run0 : Option (Grid 12) := box27686_25_gram2309_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2309_run0_eq : (box27686_25_gram2308_left.bind (run row27686Orientation.signs 20 0x602150213210827321303210703252a1a27121303210823021303210a27391732173327197318731)) = box27686_25_gram2309_run0 := by decide +kernel

private theorem box27686_25_gram2309_run : box27686_25_gram2308_left.bind (run row27686Orientation.signs 20 0x602150213210827321303210703252a1a27121303210823021303210a27391732173327197318731) = box27686_25_gram2309_run0 :=
  box27686_25_gram2309_run0_eq

private def box27686_25_gram2309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2309_run0 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram2309_left : Option (Grid 12) := box27686_25_gram2309_leftRows.map Grid.ofRows
private theorem box27686_25_gram2309_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2309_run0 0 0 1 10 (95180821442663) false = box27686_25_gram2309_left := by decide +kernel

private def box27686_25_gram2309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2309_run0 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram2309_right : Option (Grid 12) := box27686_25_gram2309_rightRows.map Grid.ofRows
private theorem box27686_25_gram2309_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2309_run0 0 0 1 10 (95180821442663) true = box27686_25_gram2309_right := by decide +kernel

private def box27686_25_gram2310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2309_left.bind (run row27686Orientation.signs 18 0x809440818471983084a781a771838173807387a1a47187317031732171a881a787a282a1))).map Grid.toRows)
private def box27686_25_gram2310_run0 : Option (Grid 12) := box27686_25_gram2310_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2310_run0_eq : (box27686_25_gram2309_left.bind (run row27686Orientation.signs 18 0x809440818471983084a781a771838173807387a1a47187317031732171a881a787a282a1)) = box27686_25_gram2310_run0 := by decide +kernel

private theorem box27686_25_gram2310_run : box27686_25_gram2309_left.bind (run row27686Orientation.signs 18 0x809440818471983084a781a771838173807387a1a47187317031732171a881a787a282a1) = box27686_25_gram2310_run0 :=
  box27686_25_gram2310_run0_eq

def box27686_25_gram2310 : Tree 12 := .close 18 0x809440818471983084a781a771838173807387a1a47187317031732171a881a787a282a1
private theorem box27686_25_gram2310_checked : box27686_25_gram2310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2309_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2310_run (by decide +kernel)

private def box27686_25_gram2311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2309_right.bind (run row27686Orientation.signs 32 0x43a761a5a4515431a62143a761a5a4515431a62143a761a5a4515431a62143a761a5a62161a5a62161a5a62161a543515471a941a621a32184a7613275a1a471a271a0516320))).map Grid.toRows)
private def box27686_25_gram2311_run0 : Option (Grid 12) := box27686_25_gram2311_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2311_run0_eq : (box27686_25_gram2309_right.bind (run row27686Orientation.signs 32 0x43a761a5a4515431a62143a761a5a4515431a62143a761a5a4515431a62143a761a5a62161a5a62161a5a62161a543515471a941a621a32184a7613275a1a471a271a0516320)) = box27686_25_gram2311_run0 := by decide +kernel

private def box27686_25_gram2311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2311_run0.bind (run row27686Orientation.signs 3 0x43a761a5a451))).map Grid.toRows)
private def box27686_25_gram2311_run32 : Option (Grid 12) := box27686_25_gram2311_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2311_run32_eq : (box27686_25_gram2311_run0.bind (run row27686Orientation.signs 3 0x43a761a5a451)) = box27686_25_gram2311_run32 := by decide +kernel

private theorem box27686_25_gram2311_run : box27686_25_gram2309_right.bind (run row27686Orientation.signs 35 0x43a761a5a4515431a62143a761a5a4515431a62143a761a5a4515431a62143a761a5a62161a5a62161a5a62161a543515471a941a621a32184a7613275a1a471a271a0516320) = box27686_25_gram2311_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x43a761a5a4515431a62143a761a5a4515431a62143a761a5a4515431a62143a761a5a62161a5a62161a5a62161a543515471a941a621a32184a7613275a1a471a271a0516320 box27686_25_gram2311_run0_eq (box27686_25_gram2311_run32_eq)

private def box27686_25_gram2311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2311_run32 0 0 3 7 (131911482532757) false).map Grid.toRows)
private def box27686_25_gram2311_left : Option (Grid 12) := box27686_25_gram2311_leftRows.map Grid.ofRows
private theorem box27686_25_gram2311_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2311_run32 0 0 3 7 (131911482532757) false = box27686_25_gram2311_left := by decide +kernel

private def box27686_25_gram2311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2311_run32 0 0 3 7 (131911482532757) true).map Grid.toRows)
private def box27686_25_gram2311_right : Option (Grid 12) := box27686_25_gram2311_rightRows.map Grid.ofRows
private theorem box27686_25_gram2311_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2311_run32 0 0 3 7 (131911482532757) true = box27686_25_gram2311_right := by decide +kernel

private def box27686_25_gram2312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2311_left.bind (run row27686Orientation.signs 32 0x409898b6807387a296718261984086b996b898b661a59671a6218621762198a084a08490a980a940984061a58493807387a282a1a62198a084a082a0984061a5a073807370314031a621))).map Grid.toRows)
private def box27686_25_gram2312_run0 : Option (Grid 12) := box27686_25_gram2312_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2312_run0_eq : (box27686_25_gram2311_left.bind (run row27686Orientation.signs 32 0x409898b6807387a296718261984086b996b898b661a59671a6218621762198a084a08490a980a940984061a58493807387a282a1a62198a084a082a0984061a5a073807370314031a621)) = box27686_25_gram2312_run0 := by decide +kernel

private def box27686_25_gram2312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2312_run0.bind (run row27686Orientation.signs 5 0x409898b6807387a29671))).map Grid.toRows)
private def box27686_25_gram2312_run32 : Option (Grid 12) := box27686_25_gram2312_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2312_run32_eq : (box27686_25_gram2312_run0.bind (run row27686Orientation.signs 5 0x409898b6807387a29671)) = box27686_25_gram2312_run32 := by decide +kernel

private theorem box27686_25_gram2312_run : box27686_25_gram2311_left.bind (run row27686Orientation.signs 37 0x409898b6807387a296718261984086b996b898b661a59671a6218621762198a084a08490a980a940984061a58493807387a282a1a62198a084a082a0984061a5a073807370314031a621) = box27686_25_gram2312_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b6807387a296718261984086b996b898b661a59671a6218621762198a084a08490a980a940984061a58493807387a282a1a62198a084a082a0984061a5a073807370314031a621 box27686_25_gram2312_run0_eq (box27686_25_gram2312_run32_eq)

def box27686_25_gram2312 : Tree 12 := .close 37 0x409898b6807387a296718261984086b996b898b661a59671a6218621762198a084a08490a980a940984061a58493807387a282a1a62198a084a082a0984061a5a073807370314031a621
private theorem box27686_25_gram2312_checked : box27686_25_gram2312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2311_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2312_run (by decide +kernel)

private def box27686_25_gram2313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2311_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_25_gram2313_run0 : Option (Grid 12) := box27686_25_gram2313_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2313_run0_eq : (box27686_25_gram2311_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_25_gram2313_run0 := by decide +kernel

private theorem box27686_25_gram2313_run : box27686_25_gram2311_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_25_gram2313_run0 :=
  box27686_25_gram2313_run0_eq

def box27686_25_gram2313 : Tree 12 := .close 2 0xa1757531
private theorem box27686_25_gram2313_checked : box27686_25_gram2313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2311_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2313_run (by decide +kernel)

def box27686_25_gram2311 : Tree 12 := .split 35 0x43a761a5a4515431a62143a761a5a4515431a62143a761a5a4515431a62143a761a5a62161a5a62161a5a62161a543515471a941a621a32184a7613275a1a471a271a0516320 3 7 (131911482532757) box27686_25_gram2312 box27686_25_gram2313
private theorem box27686_25_gram2311_checked : box27686_25_gram2311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2309_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2311_run box27686_25_gram2311_left_eq box27686_25_gram2311_right_eq box27686_25_gram2312_checked box27686_25_gram2313_checked

def box27686_25_gram2309 : Tree 12 := .split 20 0x602150213210827321303210703252a1a27121303210823021303210a27391732173327197318731 1 10 (95180821442663) box27686_25_gram2310 box27686_25_gram2311
theorem box27686_25_gram2309_checked : box27686_25_gram2309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2308_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2309_run box27686_25_gram2309_left_eq box27686_25_gram2309_right_eq box27686_25_gram2310_checked box27686_25_gram2311_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
