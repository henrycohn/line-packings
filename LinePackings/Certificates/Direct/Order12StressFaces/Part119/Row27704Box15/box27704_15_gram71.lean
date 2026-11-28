module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box15.Bounds

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram1_right.bind (run row27704Orientation.signs 17 0xb1323210613252312130321021303210213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_15_gram71_run0 : Option (Grid 12) := box27704_15_gram71_run0Rows.map Grid.ofRows
private theorem box27704_15_gram71_run0_eq : (box27704_15_gram1_right.bind (run row27704Orientation.signs 17 0xb1323210613252312130321021303210213032102130321021303210213032102130)) = box27704_15_gram71_run0 := by decide +kernel

private theorem box27704_15_gram71_run : box27704_15_gram1_right.bind (run row27704Orientation.signs 17 0xb1323210613252312130321021303210213032102130321021303210213032102130) = box27704_15_gram71_run0 :=
  box27704_15_gram71_run0_eq

private def box27704_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram71_run0 0 0 0 8 (77740127095028) false).map Grid.toRows)
private def box27704_15_gram71_left : Option (Grid 12) := box27704_15_gram71_leftRows.map Grid.ofRows
private theorem box27704_15_gram71_left_eq : splitChild? row27704Orientation.signs box27704_15_gram71_run0 0 0 0 8 (77740127095028) false = box27704_15_gram71_left := by decide +kernel

private def box27704_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram71_run0 0 0 0 8 (77740127095028) true).map Grid.toRows)
private def box27704_15_gram71_right : Option (Grid 12) := box27704_15_gram71_rightRows.map Grid.ofRows
private theorem box27704_15_gram71_right_eq : splitChild? row27704Orientation.signs box27704_15_gram71_run0 0 0 0 8 (77740127095028) true = box27704_15_gram71_right := by decide +kernel

private theorem box27704_15_gram72_run : box27704_15_gram71_left.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram71_left :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram71_left

private def box27704_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram71_left 0 0 0 8 (55747005335960) false).map Grid.toRows)
private def box27704_15_gram72_left : Option (Grid 12) := box27704_15_gram72_leftRows.map Grid.ofRows
private theorem box27704_15_gram72_left_eq : splitChild? row27704Orientation.signs box27704_15_gram71_left 0 0 0 8 (55747005335960) false = box27704_15_gram72_left := by decide +kernel

private def box27704_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram71_left 0 0 0 8 (55747005335960) true).map Grid.toRows)
private def box27704_15_gram72_right : Option (Grid 12) := box27704_15_gram72_rightRows.map Grid.ofRows
private theorem box27704_15_gram72_right_eq : splitChild? row27704Orientation.signs box27704_15_gram71_left 0 0 0 8 (55747005335960) true = box27704_15_gram72_right := by decide +kernel

private theorem box27704_15_gram73_run : box27704_15_gram72_left.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram72_left :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram72_left

private def box27704_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram72_left 0 0 0 8 (44750444456426) false).map Grid.toRows)
private def box27704_15_gram73_left : Option (Grid 12) := box27704_15_gram73_leftRows.map Grid.ofRows
private theorem box27704_15_gram73_left_eq : splitChild? row27704Orientation.signs box27704_15_gram72_left 0 0 0 8 (44750444456426) false = box27704_15_gram73_left := by decide +kernel

private def box27704_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram72_left 0 0 0 8 (44750444456426) true).map Grid.toRows)
private def box27704_15_gram73_right : Option (Grid 12) := box27704_15_gram73_rightRows.map Grid.ofRows
private theorem box27704_15_gram73_right_eq : splitChild? row27704Orientation.signs box27704_15_gram72_left 0 0 0 8 (44750444456426) true = box27704_15_gram73_right := by decide +kernel

private def box27704_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram73_left.bind (run row27704Orientation.signs 6 0x84909083a081408184908130))).map Grid.toRows)
private def box27704_15_gram74_run0 : Option (Grid 12) := box27704_15_gram74_run0Rows.map Grid.ofRows
private theorem box27704_15_gram74_run0_eq : (box27704_15_gram73_left.bind (run row27704Orientation.signs 6 0x84909083a081408184908130)) = box27704_15_gram74_run0 := by decide +kernel

private theorem box27704_15_gram74_run : box27704_15_gram73_left.bind (run row27704Orientation.signs 6 0x84909083a081408184908130) = box27704_15_gram74_run0 :=
  box27704_15_gram74_run0_eq

private def box27704_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram74_run0 0 0 2 3 (99965377022817) false).map Grid.toRows)
private def box27704_15_gram74_left : Option (Grid 12) := box27704_15_gram74_leftRows.map Grid.ofRows
private theorem box27704_15_gram74_left_eq : splitChild? row27704Orientation.signs box27704_15_gram74_run0 0 0 2 3 (99965377022817) false = box27704_15_gram74_left := by decide +kernel

private def box27704_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram74_run0 0 0 2 3 (99965377022817) true).map Grid.toRows)
private def box27704_15_gram74_right : Option (Grid 12) := box27704_15_gram74_rightRows.map Grid.ofRows
private theorem box27704_15_gram74_right_eq : splitChild? row27704Orientation.signs box27704_15_gram74_run0 0 0 2 3 (99965377022817) true = box27704_15_gram74_right := by decide +kernel

private def box27704_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram74_left.bind (run row27704Orientation.signs 8 0xa082a274a480a0824281523182302130))).map Grid.toRows)
private def box27704_15_gram75_run0 : Option (Grid 12) := box27704_15_gram75_run0Rows.map Grid.ofRows
private theorem box27704_15_gram75_run0_eq : (box27704_15_gram74_left.bind (run row27704Orientation.signs 8 0xa082a274a480a0824281523182302130)) = box27704_15_gram75_run0 := by decide +kernel

private theorem box27704_15_gram75_run : box27704_15_gram74_left.bind (run row27704Orientation.signs 8 0xa082a274a480a0824281523182302130) = box27704_15_gram75_run0 :=
  box27704_15_gram75_run0_eq

private def box27704_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram75_run0 0 0 0 8 (39252164016659) false).map Grid.toRows)
private def box27704_15_gram75_left : Option (Grid 12) := box27704_15_gram75_leftRows.map Grid.ofRows
private theorem box27704_15_gram75_left_eq : splitChild? row27704Orientation.signs box27704_15_gram75_run0 0 0 0 8 (39252164016659) false = box27704_15_gram75_left := by decide +kernel

private def box27704_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram75_run0 0 0 0 8 (39252164016659) true).map Grid.toRows)
private def box27704_15_gram75_right : Option (Grid 12) := box27704_15_gram75_rightRows.map Grid.ofRows
private theorem box27704_15_gram75_right_eq : splitChild? row27704Orientation.signs box27704_15_gram75_run0 0 0 0 8 (39252164016659) true = box27704_15_gram75_right := by decide +kernel

private def box27704_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram75_left.bind (run row27704Orientation.signs 32 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32854154315321a4804380a2b852b8b2a852a8ba85a274b263a382a0824281854154318490a4804380b296a2749083a0824281a08140818490a480928082308130))).map Grid.toRows)
private def box27704_15_gram76_run0 : Option (Grid 12) := box27704_15_gram76_run0Rows.map Grid.ofRows
private theorem box27704_15_gram76_run0_eq : (box27704_15_gram75_left.bind (run row27704Orientation.signs 32 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32854154315321a4804380a2b852b8b2a852a8ba85a274b263a382a0824281854154318490a4804380b296a2749083a0824281a08140818490a480928082308130)) = box27704_15_gram76_run0 := by decide +kernel

private def box27704_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram76_run0.bind (run row27704Orientation.signs 13 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32))).map Grid.toRows)
private def box27704_15_gram76_run32 : Option (Grid 12) := box27704_15_gram76_run32Rows.map Grid.ofRows
private theorem box27704_15_gram76_run32_eq : (box27704_15_gram76_run0.bind (run row27704Orientation.signs 13 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32)) = box27704_15_gram76_run32 := by decide +kernel

private theorem box27704_15_gram76_run : box27704_15_gram75_left.bind (run row27704Orientation.signs 45 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32854154315321a4804380a2b852b8b2a852a8ba85a274b263a382a0824281854154318490a4804380b296a2749083a0824281a08140818490a480928082308130) = box27704_15_gram76_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32854154315321a4804380a2b852b8b2a852a8ba85a274b263a382a0824281854154318490a4804380b296a2749083a0824281a08140818490a480928082308130 box27704_15_gram76_run0_eq (box27704_15_gram76_run32_eq)

def box27704_15_gram76 : Tree 12 := .close 45 0x312021a8a1b5b1a5ba85a27485a2ba82b182a182a472a152ba32854154315321a4804380a2b852b8b2a852a8ba85a274b263a382a0824281854154318490a4804380b296a2749083a0824281a08140818490a480928082308130
private theorem box27704_15_gram76_checked : box27704_15_gram76.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram76_run (by decide +kernel)

private def box27704_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram75_right.bind (run row27704Orientation.signs 25 0xa472a251a48052b852a8a274b263a182a08285218490a48052a8b296a27492839083a082428185415431a480438082308130))).map Grid.toRows)
private def box27704_15_gram77_run0 : Option (Grid 12) := box27704_15_gram77_run0Rows.map Grid.ofRows
private theorem box27704_15_gram77_run0_eq : (box27704_15_gram75_right.bind (run row27704Orientation.signs 25 0xa472a251a48052b852a8a274b263a182a08285218490a48052a8b296a27492839083a082428185415431a480438082308130)) = box27704_15_gram77_run0 := by decide +kernel

private theorem box27704_15_gram77_run : box27704_15_gram75_right.bind (run row27704Orientation.signs 25 0xa472a251a48052b852a8a274b263a182a08285218490a48052a8b296a27492839083a082428185415431a480438082308130) = box27704_15_gram77_run0 :=
  box27704_15_gram77_run0_eq

def box27704_15_gram77 : Tree 12 := .close 25 0xa472a251a48052b852a8a274b263a182a08285218490a48052a8b296a27492839083a082428185415431a480438082308130
private theorem box27704_15_gram77_checked : box27704_15_gram77.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram77_run (by decide +kernel)

def box27704_15_gram75 : Tree 12 := .split 8 0xa082a274a480a0824281523182302130 0 8 (39252164016659) box27704_15_gram76 box27704_15_gram77
private theorem box27704_15_gram75_checked : box27704_15_gram75.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram75_run box27704_15_gram75_left_eq box27704_15_gram75_right_eq box27704_15_gram76_checked box27704_15_gram77_checked

private def box27704_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram74_right.bind (run row27704Orientation.signs 20 0xa274a082a480a274a08242815231823021303210a274a4804280823021303210a082428182302130))).map Grid.toRows)
private def box27704_15_gram78_run0 : Option (Grid 12) := box27704_15_gram78_run0Rows.map Grid.ofRows
private theorem box27704_15_gram78_run0_eq : (box27704_15_gram74_right.bind (run row27704Orientation.signs 20 0xa274a082a480a274a08242815231823021303210a274a4804280823021303210a082428182302130)) = box27704_15_gram78_run0 := by decide +kernel

private theorem box27704_15_gram78_run : box27704_15_gram74_right.bind (run row27704Orientation.signs 20 0xa274a082a480a274a08242815231823021303210a274a4804280823021303210a082428182302130) = box27704_15_gram78_run0 :=
  box27704_15_gram78_run0_eq

private def box27704_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram78_run0 0 0 0 8 (39252164016659) false).map Grid.toRows)
private def box27704_15_gram78_left : Option (Grid 12) := box27704_15_gram78_leftRows.map Grid.ofRows
private theorem box27704_15_gram78_left_eq : splitChild? row27704Orientation.signs box27704_15_gram78_run0 0 0 0 8 (39252164016659) false = box27704_15_gram78_left := by decide +kernel

private def box27704_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram78_run0 0 0 0 8 (39252164016659) true).map Grid.toRows)
private def box27704_15_gram78_right : Option (Grid 12) := box27704_15_gram78_rightRows.map Grid.ofRows
private theorem box27704_15_gram78_right_eq : splitChild? row27704Orientation.signs box27704_15_gram78_run0 0 0 0 8 (39252164016659) true = box27704_15_gram78_right := by decide +kernel

private def box27704_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram78_left.bind (run row27704Orientation.signs 32 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521a48052a8b296a27465b3a182a082613242818541543192318490a4804380612065b86098a27491839083a082864242814081854154318490a480438082308130))).map Grid.toRows)
private def box27704_15_gram79_run0 : Option (Grid 12) := box27704_15_gram79_run0Rows.map Grid.ofRows
private theorem box27704_15_gram79_run0_eq : (box27704_15_gram78_left.bind (run row27704Orientation.signs 32 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521a48052a8b296a27465b3a182a082613242818541543192318490a4804380612065b86098a27491839083a082864242814081854154318490a480438082308130)) = box27704_15_gram79_run0 := by decide +kernel

private def box27704_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram79_run0.bind (run row27704Orientation.signs 13 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521))).map Grid.toRows)
private def box27704_15_gram79_run32 : Option (Grid 12) := box27704_15_gram79_run32Rows.map Grid.ofRows
private theorem box27704_15_gram79_run32_eq : (box27704_15_gram79_run0.bind (run row27704Orientation.signs 13 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521)) = box27704_15_gram79_run32 := by decide +kernel

private theorem box27704_15_gram79_run : box27704_15_gram78_left.bind (run row27704Orientation.signs 45 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521a48052a8b296a27465b3a182a082613242818541543192318490a4804380612065b86098a27491839083a082864242814081854154318490a480438082308130) = box27704_15_gram79_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521a48052a8b296a27465b3a182a082613242818541543192318490a4804380612065b86098a27491839083a082864242814081854154318490a480438082308130 box27704_15_gram79_run0_eq (box27704_15_gram79_run32_eq)

def box27704_15_gram79 : Tree 12 := .close 45 0xa472a251a48052b852a8a274b26385a2a182a082a15252618521a48052a8b296a27465b3a182a082613242818541543192318490a4804380612065b86098a27491839083a082864242814081854154318490a480438082308130
private theorem box27704_15_gram79_checked : box27704_15_gram79.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram78_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram79_run (by decide +kernel)

private def box27704_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram78_right.bind (run row27704Orientation.signs 21 0xa25152b852a8a297b263a1829742852152a8a297b2969283974242818541543143809280428082308130))).map Grid.toRows)
private def box27704_15_gram80_run0 : Option (Grid 12) := box27704_15_gram80_run0Rows.map Grid.ofRows
private theorem box27704_15_gram80_run0_eq : (box27704_15_gram78_right.bind (run row27704Orientation.signs 21 0xa25152b852a8a297b263a1829742852152a8a297b2969283974242818541543143809280428082308130)) = box27704_15_gram80_run0 := by decide +kernel

private theorem box27704_15_gram80_run : box27704_15_gram78_right.bind (run row27704Orientation.signs 21 0xa25152b852a8a297b263a1829742852152a8a297b2969283974242818541543143809280428082308130) = box27704_15_gram80_run0 :=
  box27704_15_gram80_run0_eq

def box27704_15_gram80 : Tree 12 := .close 21 0xa25152b852a8a297b263a1829742852152a8a297b2969283974242818541543143809280428082308130
private theorem box27704_15_gram80_checked : box27704_15_gram80.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram80_run (by decide +kernel)

def box27704_15_gram78 : Tree 12 := .split 20 0xa274a082a480a274a08242815231823021303210a274a4804280823021303210a082428182302130 0 8 (39252164016659) box27704_15_gram79 box27704_15_gram80
private theorem box27704_15_gram78_checked : box27704_15_gram78.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram78_run box27704_15_gram78_left_eq box27704_15_gram78_right_eq box27704_15_gram79_checked box27704_15_gram80_checked

def box27704_15_gram74 : Tree 12 := .split 6 0x84909083a081408184908130 2 3 (99965377022817) box27704_15_gram75 box27704_15_gram78
private theorem box27704_15_gram74_checked : box27704_15_gram74.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram74_run box27704_15_gram74_left_eq box27704_15_gram74_right_eq box27704_15_gram75_checked box27704_15_gram78_checked

private def box27704_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram73_right.bind (run row27704Orientation.signs 12 0x4081a0828490a28787424281408184909083408182308130))).map Grid.toRows)
private def box27704_15_gram81_run0 : Option (Grid 12) := box27704_15_gram81_run0Rows.map Grid.ofRows
private theorem box27704_15_gram81_run0_eq : (box27704_15_gram73_right.bind (run row27704Orientation.signs 12 0x4081a0828490a28787424281408184909083408182308130)) = box27704_15_gram81_run0 := by decide +kernel

private theorem box27704_15_gram81_run : box27704_15_gram73_right.bind (run row27704Orientation.signs 12 0x4081a0828490a28787424281408184909083408182308130) = box27704_15_gram81_run0 :=
  box27704_15_gram81_run0_eq

private def box27704_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram81_run0 0 0 2 3 (99965377022817) false).map Grid.toRows)
private def box27704_15_gram81_left : Option (Grid 12) := box27704_15_gram81_leftRows.map Grid.ofRows
private theorem box27704_15_gram81_left_eq : splitChild? row27704Orientation.signs box27704_15_gram81_run0 0 0 2 3 (99965377022817) false = box27704_15_gram81_left := by decide +kernel

private def box27704_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram81_run0 0 0 2 3 (99965377022817) true).map Grid.toRows)
private def box27704_15_gram81_right : Option (Grid 12) := box27704_15_gram81_rightRows.map Grid.ofRows
private theorem box27704_15_gram81_right_eq : splitChild? row27704Orientation.signs box27704_15_gram81_run0 0 0 2 3 (99965377022817) true = box27704_15_gram81_right := by decide +kernel

private def box27704_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram81_left.bind (run row27704Orientation.signs 32 0x21a8a1b5b1a521a5ba8552b385a2ba82b182a182a152ba328521532152a8a297a27452b3b263a382a18297428541a480b296a27481939283a08242815431a48043804280918082302130))).map Grid.toRows)
private def box27704_15_gram82_run0 : Option (Grid 12) := box27704_15_gram82_run0Rows.map Grid.ofRows
private theorem box27704_15_gram82_run0_eq : (box27704_15_gram81_left.bind (run row27704Orientation.signs 32 0x21a8a1b5b1a521a5ba8552b385a2ba82b182a182a152ba328521532152a8a297a27452b3b263a382a18297428541a480b296a27481939283a08242815431a48043804280918082302130)) = box27704_15_gram82_run0 := by decide +kernel

private def box27704_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram82_run0.bind (run row27704Orientation.signs 5 0x21a8a1b5b1a521a5ba85))).map Grid.toRows)
private def box27704_15_gram82_run32 : Option (Grid 12) := box27704_15_gram82_run32Rows.map Grid.ofRows
private theorem box27704_15_gram82_run32_eq : (box27704_15_gram82_run0.bind (run row27704Orientation.signs 5 0x21a8a1b5b1a521a5ba85)) = box27704_15_gram82_run32 := by decide +kernel

private theorem box27704_15_gram82_run : box27704_15_gram81_left.bind (run row27704Orientation.signs 37 0x21a8a1b5b1a521a5ba8552b385a2ba82b182a182a152ba328521532152a8a297a27452b3b263a382a18297428541a480b296a27481939283a08242815431a48043804280918082302130) = box27704_15_gram82_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0x21a8a1b5b1a521a5ba8552b385a2ba82b182a182a152ba328521532152a8a297a27452b3b263a382a18297428541a480b296a27481939283a08242815431a48043804280918082302130 box27704_15_gram82_run0_eq (box27704_15_gram82_run32_eq)

def box27704_15_gram82 : Tree 12 := .close 37 0x21a8a1b5b1a521a5ba8552b385a2ba82b182a182a152ba328521532152a8a297a27452b3b263a382a18297428541a480b296a27481939283a08242815431a48043804280918082302130
private theorem box27704_15_gram82_checked : box27704_15_gram82.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram81_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram82_run (by decide +kernel)

private def box27704_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram81_right.bind (run row27704Orientation.signs 32 0xa482a4724281a2518230321052a8a29752b39283b263a1829742852182302130321052a8a297b296a27492839742a480823021303210819392838541543143804280918082302130))).map Grid.toRows)
private def box27704_15_gram83_run0 : Option (Grid 12) := box27704_15_gram83_run0Rows.map Grid.ofRows
private theorem box27704_15_gram83_run0_eq : (box27704_15_gram81_right.bind (run row27704Orientation.signs 32 0xa482a4724281a2518230321052a8a29752b39283b263a1829742852182302130321052a8a297b296a27492839742a480823021303210819392838541543143804280918082302130)) = box27704_15_gram83_run0 := by decide +kernel

private def box27704_15_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram83_run0.bind (run row27704Orientation.signs 4 0xa482a4724281a251))).map Grid.toRows)
private def box27704_15_gram83_run32 : Option (Grid 12) := box27704_15_gram83_run32Rows.map Grid.ofRows
private theorem box27704_15_gram83_run32_eq : (box27704_15_gram83_run0.bind (run row27704Orientation.signs 4 0xa482a4724281a251)) = box27704_15_gram83_run32 := by decide +kernel

private theorem box27704_15_gram83_run : box27704_15_gram81_right.bind (run row27704Orientation.signs 36 0xa482a4724281a2518230321052a8a29752b39283b263a1829742852182302130321052a8a297b296a27492839742a480823021303210819392838541543143804280918082302130) = box27704_15_gram83_run32 :=
  run_from_eq row27704Orientation.signs 32 4 0xa482a4724281a2518230321052a8a29752b39283b263a1829742852182302130321052a8a297b296a27492839742a480823021303210819392838541543143804280918082302130 box27704_15_gram83_run0_eq (box27704_15_gram83_run32_eq)

def box27704_15_gram83 : Tree 12 := .close 36 0xa482a4724281a2518230321052a8a29752b39283b263a1829742852182302130321052a8a297b296a27492839742a480823021303210819392838541543143804280918082302130
private theorem box27704_15_gram83_checked : box27704_15_gram83.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram81_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram83_run (by decide +kernel)

def box27704_15_gram81 : Tree 12 := .split 12 0x4081a0828490a28787424281408184909083408182308130 2 3 (99965377022817) box27704_15_gram82 box27704_15_gram83
private theorem box27704_15_gram81_checked : box27704_15_gram81.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram81_run box27704_15_gram81_left_eq box27704_15_gram81_right_eq box27704_15_gram82_checked box27704_15_gram83_checked

def box27704_15_gram73 : Tree 12 := .split 0 0x0 0 8 (44750444456426) box27704_15_gram74 box27704_15_gram81
private theorem box27704_15_gram73_checked : box27704_15_gram73.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram73_run box27704_15_gram73_left_eq box27704_15_gram73_right_eq box27704_15_gram74_checked box27704_15_gram81_checked

private def box27704_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram72_right.bind (run row27704Orientation.signs 5 0x40818490908340818130))).map Grid.toRows)
private def box27704_15_gram84_run0 : Option (Grid 12) := box27704_15_gram84_run0Rows.map Grid.ofRows
private theorem box27704_15_gram84_run0_eq : (box27704_15_gram72_right.bind (run row27704Orientation.signs 5 0x40818490908340818130)) = box27704_15_gram84_run0 := by decide +kernel

private theorem box27704_15_gram84_run : box27704_15_gram72_right.bind (run row27704Orientation.signs 5 0x40818490908340818130) = box27704_15_gram84_run0 :=
  box27704_15_gram84_run0_eq

private def box27704_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram84_run0 0 0 0 8 (66743566215494) false).map Grid.toRows)
private def box27704_15_gram84_left : Option (Grid 12) := box27704_15_gram84_leftRows.map Grid.ofRows
private theorem box27704_15_gram84_left_eq : splitChild? row27704Orientation.signs box27704_15_gram84_run0 0 0 0 8 (66743566215494) false = box27704_15_gram84_left := by decide +kernel

private def box27704_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram84_run0 0 0 0 8 (66743566215494) true).map Grid.toRows)
private def box27704_15_gram84_right : Option (Grid 12) := box27704_15_gram84_rightRows.map Grid.ofRows
private theorem box27704_15_gram84_right_eq : splitChild? row27704Orientation.signs box27704_15_gram84_run0 0 0 0 8 (66743566215494) true = box27704_15_gram84_right := by decide +kernel

private def box27704_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram84_left.bind (run row27704Orientation.signs 32 0xa082a274a490a480a08285415431849043804280a287b296b9828742408184904280918082303210619492839083649242814081923184909180218082308130))).map Grid.toRows)
private def box27704_15_gram85_run0 : Option (Grid 12) := box27704_15_gram85_run0Rows.map Grid.ofRows
private theorem box27704_15_gram85_run0_eq : (box27704_15_gram84_left.bind (run row27704Orientation.signs 32 0xa082a274a490a480a08285415431849043804280a287b296b9828742408184904280918082303210619492839083649242814081923184909180218082308130)) = box27704_15_gram85_run0 := by decide +kernel

private theorem box27704_15_gram85_run : box27704_15_gram84_left.bind (run row27704Orientation.signs 32 0xa082a274a490a480a08285415431849043804280a287b296b9828742408184904280918082303210619492839083649242814081923184909180218082308130) = box27704_15_gram85_run0 :=
  box27704_15_gram85_run0_eq

private def box27704_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram85_run0 0 0 2 3 (99792222415941) false).map Grid.toRows)
private def box27704_15_gram85_left : Option (Grid 12) := box27704_15_gram85_leftRows.map Grid.ofRows
private theorem box27704_15_gram85_left_eq : splitChild? row27704Orientation.signs box27704_15_gram85_run0 0 0 2 3 (99792222415941) false = box27704_15_gram85_left := by decide +kernel

private def box27704_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram85_run0 0 0 2 3 (99792222415941) true).map Grid.toRows)
private def box27704_15_gram85_right : Option (Grid 12) := box27704_15_gram85_rightRows.map Grid.ofRows
private theorem box27704_15_gram85_right_eq : splitChild? row27704Orientation.signs box27704_15_gram85_run0 0 0 2 3 (99792222415941) true = box27704_15_gram85_right := by decide +kernel

private def box27704_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram85_left.bind (run row27704Orientation.signs 21 0x216565b352a3a382a352532152a8a297a27452b39283b2639742613242819231a490a480428082302130))).map Grid.toRows)
private def box27704_15_gram86_run0 : Option (Grid 12) := box27704_15_gram86_run0Rows.map Grid.ofRows
private theorem box27704_15_gram86_run0_eq : (box27704_15_gram85_left.bind (run row27704Orientation.signs 21 0x216565b352a3a382a352532152a8a297a27452b39283b2639742613242819231a490a480428082302130)) = box27704_15_gram86_run0 := by decide +kernel

private theorem box27704_15_gram86_run : box27704_15_gram85_left.bind (run row27704Orientation.signs 21 0x216565b352a3a382a352532152a8a297a27452b39283b2639742613242819231a490a480428082302130) = box27704_15_gram86_run0 :=
  box27704_15_gram86_run0_eq

def box27704_15_gram86 : Tree 12 := .close 21 0x216565b352a3a382a352532152a8a297a27452b39283b2639742613242819231a490a480428082302130
private theorem box27704_15_gram86_checked : box27704_15_gram86.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram86_run (by decide +kernel)

private def box27704_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram85_right.bind (run row27704Orientation.signs 20 0x21a552b3a1825321321052a8a297a27452b3a1939283b263a382974242819231a490428082302130))).map Grid.toRows)
private def box27704_15_gram87_run0 : Option (Grid 12) := box27704_15_gram87_run0Rows.map Grid.ofRows
private theorem box27704_15_gram87_run0_eq : (box27704_15_gram85_right.bind (run row27704Orientation.signs 20 0x21a552b3a1825321321052a8a297a27452b3a1939283b263a382974242819231a490428082302130)) = box27704_15_gram87_run0 := by decide +kernel

private theorem box27704_15_gram87_run : box27704_15_gram85_right.bind (run row27704Orientation.signs 20 0x21a552b3a1825321321052a8a297a27452b3a1939283b263a382974242819231a490428082302130) = box27704_15_gram87_run0 :=
  box27704_15_gram87_run0_eq

def box27704_15_gram87 : Tree 12 := .close 20 0x21a552b3a1825321321052a8a297a27452b3a1939283b263a382974242819231a490428082302130
private theorem box27704_15_gram87_checked : box27704_15_gram87.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram85_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram87_run (by decide +kernel)

def box27704_15_gram85 : Tree 12 := .split 32 0xa082a274a490a480a08285415431849043804280a287b296b9828742408184904280918082303210619492839083649242814081923184909180218082308130 2 3 (99792222415941) box27704_15_gram86 box27704_15_gram87
private theorem box27704_15_gram85_checked : box27704_15_gram85.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram85_run box27704_15_gram85_left_eq box27704_15_gram85_right_eq box27704_15_gram86_checked box27704_15_gram87_checked

private def box27704_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram84_right.bind (run row27704Orientation.signs 32 0x21a552a3a253a382a18252a8a297a274428185415431a4908490a4804380974052b3b2637092a0827082974240818490a287b2969283a0839083b9828742428187418490928082308130))).map Grid.toRows)
private def box27704_15_gram88_run0 : Option (Grid 12) := box27704_15_gram88_run0Rows.map Grid.ofRows
private theorem box27704_15_gram88_run0_eq : (box27704_15_gram84_right.bind (run row27704Orientation.signs 32 0x21a552a3a253a382a18252a8a297a274428185415431a4908490a4804380974052b3b2637092a0827082974240818490a287b2969283a0839083b9828742428187418490928082308130)) = box27704_15_gram88_run0 := by decide +kernel

private def box27704_15_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram88_run0.bind (run row27704Orientation.signs 5 0x21a552a3a253a382a182))).map Grid.toRows)
private def box27704_15_gram88_run32 : Option (Grid 12) := box27704_15_gram88_run32Rows.map Grid.ofRows
private theorem box27704_15_gram88_run32_eq : (box27704_15_gram88_run0.bind (run row27704Orientation.signs 5 0x21a552a3a253a382a182)) = box27704_15_gram88_run32 := by decide +kernel

private theorem box27704_15_gram88_run : box27704_15_gram84_right.bind (run row27704Orientation.signs 37 0x21a552a3a253a382a18252a8a297a274428185415431a4908490a4804380974052b3b2637092a0827082974240818490a287b2969283a0839083b9828742428187418490928082308130) = box27704_15_gram88_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0x21a552a3a253a382a18252a8a297a274428185415431a4908490a4804380974052b3b2637092a0827082974240818490a287b2969283a0839083b9828742428187418490928082308130 box27704_15_gram88_run0_eq (box27704_15_gram88_run32_eq)

def box27704_15_gram88 : Tree 12 := .close 37 0x21a552a3a253a382a18252a8a297a274428185415431a4908490a4804380974052b3b2637092a0827082974240818490a287b2969283a0839083b9828742428187418490928082308130
private theorem box27704_15_gram88_checked : box27704_15_gram88.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram88_run (by decide +kernel)

def box27704_15_gram84 : Tree 12 := .split 5 0x40818490908340818130 0 8 (66743566215494) box27704_15_gram85 box27704_15_gram88
private theorem box27704_15_gram84_checked : box27704_15_gram84.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram72_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram84_run box27704_15_gram84_left_eq box27704_15_gram84_right_eq box27704_15_gram85_checked box27704_15_gram88_checked

def box27704_15_gram72 : Tree 12 := .split 0 0x0 0 8 (55747005335960) box27704_15_gram73 box27704_15_gram84
private theorem box27704_15_gram72_checked : box27704_15_gram72.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram71_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram72_run box27704_15_gram72_left_eq box27704_15_gram72_right_eq box27704_15_gram73_checked box27704_15_gram84_checked

private def box27704_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram71_right.bind (run row27704Orientation.signs 8 0x61b352b392839083b263b28182308130))).map Grid.toRows)
private def box27704_15_gram89_run0 : Option (Grid 12) := box27704_15_gram89_run0Rows.map Grid.ofRows
private theorem box27704_15_gram89_run0_eq : (box27704_15_gram71_right.bind (run row27704Orientation.signs 8 0x61b352b392839083b263b28182308130)) = box27704_15_gram89_run0 := by decide +kernel

private theorem box27704_15_gram89_run : box27704_15_gram71_right.bind (run row27704Orientation.signs 8 0x61b352b392839083b263b28182308130) = box27704_15_gram89_run0 :=
  box27704_15_gram89_run0_eq

private def box27704_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram89_run0 0 0 0 8 (99733248854096) false).map Grid.toRows)
private def box27704_15_gram89_left : Option (Grid 12) := box27704_15_gram89_leftRows.map Grid.ofRows
private theorem box27704_15_gram89_left_eq : splitChild? row27704Orientation.signs box27704_15_gram89_run0 0 0 0 8 (99733248854096) false = box27704_15_gram89_left := by decide +kernel

private def box27704_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram89_run0 0 0 0 8 (99733248854096) true).map Grid.toRows)
private def box27704_15_gram89_right : Option (Grid 12) := box27704_15_gram89_rightRows.map Grid.ofRows
private theorem box27704_15_gram89_right_eq : splitChild? row27704Orientation.signs box27704_15_gram89_run0 0 0 0 8 (99733248854096) true = box27704_15_gram89_right := by decide +kernel

private def box27704_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram89_left.bind (run row27704Orientation.signs 32 0x7092974070924081849097407092408184909740709297407092408184909740709240815261849097407092613240818490619492839083649270829742428140818741918082308130))).map Grid.toRows)
private def box27704_15_gram90_run0 : Option (Grid 12) := box27704_15_gram90_run0Rows.map Grid.ofRows
private theorem box27704_15_gram90_run0_eq : (box27704_15_gram89_left.bind (run row27704Orientation.signs 32 0x7092974070924081849097407092408184909740709297407092408184909740709240815261849097407092613240818490619492839083649270829742428140818741918082308130)) = box27704_15_gram90_run0 := by decide +kernel

private def box27704_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram90_run0.bind (run row27704Orientation.signs 5 0x70929740709240818490))).map Grid.toRows)
private def box27704_15_gram90_run32 : Option (Grid 12) := box27704_15_gram90_run32Rows.map Grid.ofRows
private theorem box27704_15_gram90_run32_eq : (box27704_15_gram90_run0.bind (run row27704Orientation.signs 5 0x70929740709240818490)) = box27704_15_gram90_run32 := by decide +kernel

private theorem box27704_15_gram90_run : box27704_15_gram89_left.bind (run row27704Orientation.signs 37 0x7092974070924081849097407092408184909740709297407092408184909740709240815261849097407092613240818490619492839083649270829742428140818741918082308130) = box27704_15_gram90_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0x7092974070924081849097407092408184909740709297407092408184909740709240815261849097407092613240818490619492839083649270829742428140818741918082308130 box27704_15_gram90_run0_eq (box27704_15_gram90_run32_eq)

private def box27704_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram90_run32 0 0 0 8 (88736687974562) false).map Grid.toRows)
private def box27704_15_gram90_left : Option (Grid 12) := box27704_15_gram90_leftRows.map Grid.ofRows
private theorem box27704_15_gram90_left_eq : splitChild? row27704Orientation.signs box27704_15_gram90_run32 0 0 0 8 (88736687974562) false = box27704_15_gram90_left := by decide +kernel

private def box27704_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram90_run32 0 0 0 8 (88736687974562) true).map Grid.toRows)
private def box27704_15_gram90_right : Option (Grid 12) := box27704_15_gram90_rightRows.map Grid.ofRows
private theorem box27704_15_gram90_right_eq : splitChild? row27704Orientation.signs box27704_15_gram90_run32 0 0 0 8 (88736687974562) true = box27704_15_gram90_right := by decide +kernel

private def box27704_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram90_left.bind (run row27704Orientation.signs 21 0x21a552a3a382a18252a8a297a28787418790974090837192709240819231852184909180974082308130))).map Grid.toRows)
private def box27704_15_gram91_run0 : Option (Grid 12) := box27704_15_gram91_run0Rows.map Grid.ofRows
private theorem box27704_15_gram91_run0_eq : (box27704_15_gram90_left.bind (run row27704Orientation.signs 21 0x21a552a3a382a18252a8a297a28787418790974090837192709240819231852184909180974082308130)) = box27704_15_gram91_run0 := by decide +kernel

private theorem box27704_15_gram91_run : box27704_15_gram90_left.bind (run row27704Orientation.signs 21 0x21a552a3a382a18252a8a297a28787418790974090837192709240819231852184909180974082308130) = box27704_15_gram91_run0 :=
  box27704_15_gram91_run0_eq

def box27704_15_gram91 : Tree 12 := .close 21 0x21a552a3a382a18252a8a297a28787418790974090837192709240819231852184909180974082308130
private theorem box27704_15_gram91_checked : box27704_15_gram91.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram91_run (by decide +kernel)

private def box27704_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram90_right.bind (run row27704Orientation.signs 32 0x2165619465b352b352a391a2a382a152648186216521532152a952a8a297a27495218521a4909180974052b3a193b283a2839283a08390837092a0824281408195319280918082308130))).map Grid.toRows)
private def box27704_15_gram92_run0 : Option (Grid 12) := box27704_15_gram92_run0Rows.map Grid.ofRows
private theorem box27704_15_gram92_run0_eq : (box27704_15_gram90_right.bind (run row27704Orientation.signs 32 0x2165619465b352b352a391a2a382a152648186216521532152a952a8a297a27495218521a4909180974052b3a193b283a2839283a08390837092a0824281408195319280918082308130)) = box27704_15_gram92_run0 := by decide +kernel

private def box27704_15_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram92_run0.bind (run row27704Orientation.signs 5 0x2165619465b352b352a3))).map Grid.toRows)
private def box27704_15_gram92_run32 : Option (Grid 12) := box27704_15_gram92_run32Rows.map Grid.ofRows
private theorem box27704_15_gram92_run32_eq : (box27704_15_gram92_run0.bind (run row27704Orientation.signs 5 0x2165619465b352b352a3)) = box27704_15_gram92_run32 := by decide +kernel

private theorem box27704_15_gram92_run : box27704_15_gram90_right.bind (run row27704Orientation.signs 37 0x2165619465b352b352a391a2a382a152648186216521532152a952a8a297a27495218521a4909180974052b3a193b283a2839283a08390837092a0824281408195319280918082308130) = box27704_15_gram92_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0x2165619465b352b352a391a2a382a152648186216521532152a952a8a297a27495218521a4909180974052b3a193b283a2839283a08390837092a0824281408195319280918082308130 box27704_15_gram92_run0_eq (box27704_15_gram92_run32_eq)

def box27704_15_gram92 : Tree 12 := .close 37 0x2165619465b352b352a391a2a382a152648186216521532152a952a8a297a27495218521a4909180974052b3a193b283a2839283a08390837092a0824281408195319280918082308130
private theorem box27704_15_gram92_checked : box27704_15_gram92.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram92_run (by decide +kernel)

def box27704_15_gram90 : Tree 12 := .split 37 0x7092974070924081849097407092408184909740709297407092408184909740709240815261849097407092613240818490619492839083649270829742428140818741918082308130 0 8 (88736687974562) box27704_15_gram91 box27704_15_gram92
private theorem box27704_15_gram90_checked : box27704_15_gram90.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box27704_15_gram90_run box27704_15_gram90_left_eq box27704_15_gram90_right_eq box27704_15_gram91_checked box27704_15_gram92_checked

private def box27704_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram89_right.bind (run row27704Orientation.signs 32 0x709297407092974070925021974052b3b2837092b398b986526186219740708297426132428187418490619495b39283a0839083b98271826481408187418621918082308130))).map Grid.toRows)
private def box27704_15_gram93_run0 : Option (Grid 12) := box27704_15_gram93_run0Rows.map Grid.ofRows
private theorem box27704_15_gram93_run0_eq : (box27704_15_gram89_right.bind (run row27704Orientation.signs 32 0x709297407092974070925021974052b3b2837092b398b986526186219740708297426132428187418490619495b39283a0839083b98271826481408187418621918082308130)) = box27704_15_gram93_run0 := by decide +kernel

private def box27704_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram93_run0.bind (run row27704Orientation.signs 3 0x709297407092))).map Grid.toRows)
private def box27704_15_gram93_run32 : Option (Grid 12) := box27704_15_gram93_run32Rows.map Grid.ofRows
private theorem box27704_15_gram93_run32_eq : (box27704_15_gram93_run0.bind (run row27704Orientation.signs 3 0x709297407092)) = box27704_15_gram93_run32 := by decide +kernel

private theorem box27704_15_gram93_run : box27704_15_gram89_right.bind (run row27704Orientation.signs 35 0x709297407092974070925021974052b3b2837092b398b986526186219740708297426132428187418490619495b39283a0839083b98271826481408187418621918082308130) = box27704_15_gram93_run32 :=
  run_from_eq row27704Orientation.signs 32 3 0x709297407092974070925021974052b3b2837092b398b986526186219740708297426132428187418490619495b39283a0839083b98271826481408187418621918082308130 box27704_15_gram93_run0_eq (box27704_15_gram93_run32_eq)

private def box27704_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram93_run32 0 0 0 8 (110729809733630) false).map Grid.toRows)
private def box27704_15_gram93_left : Option (Grid 12) := box27704_15_gram93_leftRows.map Grid.ofRows
private theorem box27704_15_gram93_left_eq : splitChild? row27704Orientation.signs box27704_15_gram93_run32 0 0 0 8 (110729809733630) false = box27704_15_gram93_left := by decide +kernel

private def box27704_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram93_run32 0 0 0 8 (110729809733630) true).map Grid.toRows)
private def box27704_15_gram93_right : Option (Grid 12) := box27704_15_gram93_rightRows.map Grid.ofRows
private theorem box27704_15_gram93_right_eq : splitChild? row27704Orientation.signs box27704_15_gram93_run32 0 0 0 8 (110729809733630) true = box27704_15_gram93_right := by decide +kernel

private def box27704_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram93_left.bind (run row27704Orientation.signs 22 0xa350531050a9a398a097709297a0a9709740928390837092a382a082408195218490a2809180974082308130))).map Grid.toRows)
private def box27704_15_gram94_run0 : Option (Grid 12) := box27704_15_gram94_run0Rows.map Grid.ofRows
private theorem box27704_15_gram94_run0_eq : (box27704_15_gram93_left.bind (run row27704Orientation.signs 22 0xa350531050a9a398a097709297a0a9709740928390837092a382a082408195218490a2809180974082308130)) = box27704_15_gram94_run0 := by decide +kernel

private theorem box27704_15_gram94_run : box27704_15_gram93_left.bind (run row27704Orientation.signs 22 0xa350531050a9a398a097709297a0a9709740928390837092a382a082408195218490a2809180974082308130) = box27704_15_gram94_run0 :=
  box27704_15_gram94_run0_eq

def box27704_15_gram94 : Tree 12 := .close 22 0xa350531050a9a398a097709297a0a9709740928390837092a382a082408195218490a2809180974082308130
private theorem box27704_15_gram94_checked : box27704_15_gram94.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram93_left = true :=
  Tree.checkToFrom_close_eq box27704_15_gram94_run (by decide +kernel)

private def box27704_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram93_right.bind (run row27704Orientation.signs 10 0xa970972070a99283a0839083a082a28097408230))).map Grid.toRows)
private def box27704_15_gram95_run0 : Option (Grid 12) := box27704_15_gram95_run0Rows.map Grid.ofRows
private theorem box27704_15_gram95_run0_eq : (box27704_15_gram93_right.bind (run row27704Orientation.signs 10 0xa970972070a99283a0839083a082a28097408230)) = box27704_15_gram95_run0 := by decide +kernel

private theorem box27704_15_gram95_run : box27704_15_gram93_right.bind (run row27704Orientation.signs 10 0xa970972070a99283a0839083a082a28097408230) = box27704_15_gram95_run0 :=
  box27704_15_gram95_run0_eq

def box27704_15_gram95 : Tree 12 := .close 10 0xa970972070a99283a0839083a082a28097408230
private theorem box27704_15_gram95_checked : box27704_15_gram95.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram93_right = true :=
  Tree.checkToFrom_close_eq box27704_15_gram95_run (by decide +kernel)

def box27704_15_gram93 : Tree 12 := .split 35 0x709297407092974070925021974052b3b2837092b398b986526186219740708297426132428187418490619495b39283a0839083b98271826481408187418621918082308130 0 8 (110729809733630) box27704_15_gram94 box27704_15_gram95
private theorem box27704_15_gram93_checked : box27704_15_gram93.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram89_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram93_run box27704_15_gram93_left_eq box27704_15_gram93_right_eq box27704_15_gram94_checked box27704_15_gram95_checked

def box27704_15_gram89 : Tree 12 := .split 8 0x61b352b392839083b263b28182308130 0 8 (99733248854096) box27704_15_gram90 box27704_15_gram93
private theorem box27704_15_gram89_checked : box27704_15_gram89.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram71_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram89_run box27704_15_gram89_left_eq box27704_15_gram89_right_eq box27704_15_gram90_checked box27704_15_gram93_checked

def box27704_15_gram71 : Tree 12 := .split 17 0xb1323210613252312130321021303210213032102130321021303210213032102130 0 8 (77740127095028) box27704_15_gram72 box27704_15_gram89
theorem box27704_15_gram71_checked : box27704_15_gram71.checkToFrom row27704Orientation.signs (fun _ => false) box27704_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_15_gram71_run box27704_15_gram71_left_eq box27704_15_gram71_right_eq box27704_15_gram72_checked box27704_15_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
