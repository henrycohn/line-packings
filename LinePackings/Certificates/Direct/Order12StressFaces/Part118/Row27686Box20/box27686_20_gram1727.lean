module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1726_left.bind (run row27686Orientation.signs 23 0x6320602121306120321082732130321021303210213032102130321021303210a251213032108230213032718731))).map Grid.toRows)
private def box27686_20_gram1727_run0 : Option (Grid 12) := box27686_20_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1727_run0_eq : (box27686_20_gram1726_left.bind (run row27686Orientation.signs 23 0x6320602121306120321082732130321021303210213032102130321021303210a251213032108230213032718731)) = box27686_20_gram1727_run0 := by decide +kernel

private theorem box27686_20_gram1727_run : box27686_20_gram1726_left.bind (run row27686Orientation.signs 23 0x6320602121306120321082732130321021303210213032102130321021303210a251213032108230213032718731) = box27686_20_gram1727_run0 :=
  box27686_20_gram1727_run0_eq

private def box27686_20_gram1727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1727_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram1727_left : Option (Grid 12) := box27686_20_gram1727_leftRows.map Grid.ofRows
private theorem box27686_20_gram1727_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1727_run0 0 0 1 10 (93128684350646) false = box27686_20_gram1727_left := by decide +kernel

private def box27686_20_gram1727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1727_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram1727_right : Option (Grid 12) := box27686_20_gram1727_rightRows.map Grid.ofRows
private theorem box27686_20_gram1727_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1727_run0 0 0 1 10 (93128684350646) true = box27686_20_gram1727_right := by decide +kernel

private def box27686_20_gram1728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1727_left.bind (run row27686Orientation.signs 9 0x71a881a7718387a1873171a887a282a1a271))).map Grid.toRows)
private def box27686_20_gram1728_run0 : Option (Grid 12) := box27686_20_gram1728_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1728_run0_eq : (box27686_20_gram1727_left.bind (run row27686Orientation.signs 9 0x71a881a7718387a1873171a887a282a1a271)) = box27686_20_gram1728_run0 := by decide +kernel

private theorem box27686_20_gram1728_run : box27686_20_gram1727_left.bind (run row27686Orientation.signs 9 0x71a881a7718387a1873171a887a282a1a271) = box27686_20_gram1728_run0 :=
  box27686_20_gram1728_run0_eq

def box27686_20_gram1728 : Tree 12 := .close 9 0x71a881a7718387a1873171a887a282a1a271
private theorem box27686_20_gram1728_checked : box27686_20_gram1728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1727_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1728_run (by decide +kernel)

private def box27686_20_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1727_right.bind (run row27686Orientation.signs 8 0xa0517051a321502175a152a1a471a271))).map Grid.toRows)
private def box27686_20_gram1729_run0 : Option (Grid 12) := box27686_20_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1729_run0_eq : (box27686_20_gram1727_right.bind (run row27686Orientation.signs 8 0xa0517051a321502175a152a1a471a271)) = box27686_20_gram1729_run0 := by decide +kernel

private theorem box27686_20_gram1729_run : box27686_20_gram1727_right.bind (run row27686Orientation.signs 8 0xa0517051a321502175a152a1a471a271) = box27686_20_gram1729_run0 :=
  box27686_20_gram1729_run0_eq

private def box27686_20_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1729_run0 0 0 3 7 (133561564198642) false).map Grid.toRows)
private def box27686_20_gram1729_left : Option (Grid 12) := box27686_20_gram1729_leftRows.map Grid.ofRows
private theorem box27686_20_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1729_run0 0 0 3 7 (133561564198642) false = box27686_20_gram1729_left := by decide +kernel

private def box27686_20_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1729_run0 0 0 3 7 (133561564198642) true).map Grid.toRows)
private def box27686_20_gram1729_right : Option (Grid 12) := box27686_20_gram1729_rightRows.map Grid.ofRows
private theorem box27686_20_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1729_run0 0 0 3 7 (133561564198642) true = box27686_20_gram1729_right := by decide +kernel

private def box27686_20_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1729_left.bind (run row27686Orientation.signs 32 0xa382a372a281826186b996b861a59671a62186217621984061a597834081a62184a08490984061a576534081a62184a0849061a54081a62184a08490983061a58273807387a1a62161a587a282a1a62184a082a091736173a07380737031))).map Grid.toRows)
private def box27686_20_gram1730_run0 : Option (Grid 12) := box27686_20_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1730_run0_eq : (box27686_20_gram1729_left.bind (run row27686Orientation.signs 32 0xa382a372a281826186b996b861a59671a62186217621984061a597834081a62184a08490984061a576534081a62184a0849061a54081a62184a08490983061a58273807387a1a62161a587a282a1a62184a082a091736173a07380737031)) = box27686_20_gram1730_run0 := by decide +kernel

private def box27686_20_gram1730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1730_run0.bind (run row27686Orientation.signs 15 0xa382a372a281826186b996b861a59671a62186217621984061a597834081))).map Grid.toRows)
private def box27686_20_gram1730_run32 : Option (Grid 12) := box27686_20_gram1730_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1730_run32_eq : (box27686_20_gram1730_run0.bind (run row27686Orientation.signs 15 0xa382a372a281826186b996b861a59671a62186217621984061a597834081)) = box27686_20_gram1730_run32 := by decide +kernel

private theorem box27686_20_gram1730_run : box27686_20_gram1729_left.bind (run row27686Orientation.signs 47 0xa382a372a281826186b996b861a59671a62186217621984061a597834081a62184a08490984061a576534081a62184a0849061a54081a62184a08490983061a58273807387a1a62161a587a282a1a62184a082a091736173a07380737031) = box27686_20_gram1730_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa382a372a281826186b996b861a59671a62186217621984061a597834081a62184a08490984061a576534081a62184a0849061a54081a62184a08490983061a58273807387a1a62161a587a282a1a62184a082a091736173a07380737031 box27686_20_gram1730_run0_eq (box27686_20_gram1730_run32_eq)

def box27686_20_gram1730 : Tree 12 := .close 47 0xa382a372a281826186b996b861a59671a62186217621984061a597834081a62184a08490984061a576534081a62184a0849061a54081a62184a08490983061a58273807387a1a62161a587a282a1a62184a082a091736173a07380737031
private theorem box27686_20_gram1730_checked : box27686_20_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1729_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1730_run (by decide +kernel)

private def box27686_20_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1729_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_20_gram1731_run0 : Option (Grid 12) := box27686_20_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1731_run0_eq : (box27686_20_gram1729_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_20_gram1731_run0 := by decide +kernel

private theorem box27686_20_gram1731_run : box27686_20_gram1729_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_20_gram1731_run0 :=
  box27686_20_gram1731_run0_eq

def box27686_20_gram1731 : Tree 12 := .close 2 0xa1757531
private theorem box27686_20_gram1731_checked : box27686_20_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1729_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1731_run (by decide +kernel)

def box27686_20_gram1729 : Tree 12 := .split 8 0xa0517051a321502175a152a1a471a271 3 7 (133561564198642) box27686_20_gram1730 box27686_20_gram1731
private theorem box27686_20_gram1729_checked : box27686_20_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1727_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1729_run box27686_20_gram1729_left_eq box27686_20_gram1729_right_eq box27686_20_gram1730_checked box27686_20_gram1731_checked

def box27686_20_gram1727 : Tree 12 := .split 23 0x6320602121306120321082732130321021303210213032102130321021303210a251213032108230213032718731 1 10 (93128684350646) box27686_20_gram1728 box27686_20_gram1729
theorem box27686_20_gram1727_checked : box27686_20_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1726_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1727_run box27686_20_gram1727_left_eq box27686_20_gram1727_right_eq box27686_20_gram1728_checked box27686_20_gram1729_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
