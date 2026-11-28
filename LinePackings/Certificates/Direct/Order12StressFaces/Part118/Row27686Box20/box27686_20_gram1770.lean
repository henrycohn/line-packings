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
private def box27686_20_gram1770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1732_right.bind (run row27686Orientation.signs 12 0x82733210213032102130a2739273a3714371327187317531))).map Grid.toRows)
private def box27686_20_gram1770_run0 : Option (Grid 12) := box27686_20_gram1770_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1770_run0_eq : (box27686_20_gram1732_right.bind (run row27686Orientation.signs 12 0x82733210213032102130a2739273a3714371327187317531)) = box27686_20_gram1770_run0 := by decide +kernel

private theorem box27686_20_gram1770_run : box27686_20_gram1732_right.bind (run row27686Orientation.signs 12 0x82733210213032102130a2739273a3714371327187317531) = box27686_20_gram1770_run0 :=
  box27686_20_gram1770_run0_eq

private def box27686_20_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1770_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram1770_left : Option (Grid 12) := box27686_20_gram1770_leftRows.map Grid.ofRows
private theorem box27686_20_gram1770_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1770_run0 0 0 1 10 (93128684350646) false = box27686_20_gram1770_left := by decide +kernel

private def box27686_20_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1770_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram1770_right : Option (Grid 12) := box27686_20_gram1770_rightRows.map Grid.ofRows
private theorem box27686_20_gram1770_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1770_run0 0 0 1 10 (93128684350646) true = box27686_20_gram1770_right := by decide +kernel

private def box27686_20_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1770_left.bind (run row27686Orientation.signs 10 0x9174718387a1973181a7917497837183817387a1))).map Grid.toRows)
private def box27686_20_gram1771_run0 : Option (Grid 12) := box27686_20_gram1771_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1771_run0_eq : (box27686_20_gram1770_left.bind (run row27686Orientation.signs 10 0x9174718387a1973181a7917497837183817387a1)) = box27686_20_gram1771_run0 := by decide +kernel

private theorem box27686_20_gram1771_run : box27686_20_gram1770_left.bind (run row27686Orientation.signs 10 0x9174718387a1973181a7917497837183817387a1) = box27686_20_gram1771_run0 :=
  box27686_20_gram1771_run0_eq

def box27686_20_gram1771 : Tree 12 := .close 10 0x9174718387a1973181a7917497837183817387a1
private theorem box27686_20_gram1771_checked : box27686_20_gram1771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1770_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1771_run (by decide +kernel)

private def box27686_20_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1770_right.bind (run row27686Orientation.signs 8 0x87a1a051504387a275a154a182a1a271))).map Grid.toRows)
private def box27686_20_gram1772_run0 : Option (Grid 12) := box27686_20_gram1772_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1772_run0_eq : (box27686_20_gram1770_right.bind (run row27686Orientation.signs 8 0x87a1a051504387a275a154a182a1a271)) = box27686_20_gram1772_run0 := by decide +kernel

private theorem box27686_20_gram1772_run : box27686_20_gram1770_right.bind (run row27686Orientation.signs 8 0x87a1a051504387a275a154a182a1a271) = box27686_20_gram1772_run0 :=
  box27686_20_gram1772_run0_eq

private def box27686_20_gram1772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1772_run0 0 0 1 7 (-39137037503670) false).map Grid.toRows)
private def box27686_20_gram1772_left : Option (Grid 12) := box27686_20_gram1772_leftRows.map Grid.ofRows
private theorem box27686_20_gram1772_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1772_run0 0 0 1 7 (-39137037503670) false = box27686_20_gram1772_left := by decide +kernel

private def box27686_20_gram1772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1772_run0 0 0 1 7 (-39137037503670) true).map Grid.toRows)
private def box27686_20_gram1772_right : Option (Grid 12) := box27686_20_gram1772_rightRows.map Grid.ofRows
private theorem box27686_20_gram1772_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1772_run0 0 0 1 7 (-39137037503670) true = box27686_20_gram1772_right := by decide +kernel

private def box27686_20_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1772_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531))).map Grid.toRows)
private def box27686_20_gram1773_run0 : Option (Grid 12) := box27686_20_gram1773_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1773_run0_eq : (box27686_20_gram1772_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531)) = box27686_20_gram1773_run0 := by decide +kernel

private theorem box27686_20_gram1773_run : box27686_20_gram1772_left.bind (run row27686Orientation.signs 5 0x81a771a5a17587317531) = box27686_20_gram1773_run0 :=
  box27686_20_gram1773_run0_eq

def box27686_20_gram1773 : Tree 12 := .close 5 0x81a771a5a17587317531
private theorem box27686_20_gram1773_checked : box27686_20_gram1773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1772_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1773_run (by decide +kernel)

private def box27686_20_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1772_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759871867195717621617576217692615252719741923192a0a940213032a74093a983a0739143a37275a19871a471a3714371a271705197317031))).map Grid.toRows)
private def box27686_20_gram1774_run0 : Option (Grid 12) := box27686_20_gram1774_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1774_run0_eq : (box27686_20_gram1772_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759871867195717621617576217692615252719741923192a0a940213032a74093a983a0739143a37275a19871a471a3714371a271705197317031)) = box27686_20_gram1774_run0 := by decide +kernel

private def box27686_20_gram1774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1774_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_20_gram1774_run32 : Option (Grid 12) := box27686_20_gram1774_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1774_run32_eq : (box27686_20_gram1774_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_20_gram1774_run32 := by decide +kernel

private theorem box27686_20_gram1774_run : box27686_20_gram1772_right.bind (run row27686Orientation.signs 33 0x86b996b898b696759871867195717621617576217692615252719741923192a0a940213032a74093a983a0739143a37275a19871a471a3714371a271705197317031) = box27686_20_gram1774_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b696759871867195717621617576217692615252719741923192a0a940213032a74093a983a0739143a37275a19871a471a3714371a271705197317031 box27686_20_gram1774_run0_eq (box27686_20_gram1774_run32_eq)

def box27686_20_gram1774 : Tree 12 := .close 33 0x86b996b898b696759871867195717621617576217692615252719741923192a0a940213032a74093a983a0739143a37275a19871a471a3714371a271705197317031
private theorem box27686_20_gram1774_checked : box27686_20_gram1774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1772_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1774_run (by decide +kernel)

def box27686_20_gram1772 : Tree 12 := .split 8 0x87a1a051504387a275a154a182a1a271 1 7 (-39137037503670) box27686_20_gram1773 box27686_20_gram1774
private theorem box27686_20_gram1772_checked : box27686_20_gram1772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1770_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1772_run box27686_20_gram1772_left_eq box27686_20_gram1772_right_eq box27686_20_gram1773_checked box27686_20_gram1774_checked

def box27686_20_gram1770 : Tree 12 := .split 12 0x82733210213032102130a2739273a3714371327187317531 1 10 (93128684350646) box27686_20_gram1771 box27686_20_gram1772
theorem box27686_20_gram1770_checked : box27686_20_gram1770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1732_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1770_run box27686_20_gram1770_left_eq box27686_20_gram1770_right_eq box27686_20_gram1771_checked box27686_20_gram1772_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
