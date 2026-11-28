module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part132.Row29218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29218 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29218_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29218Pattern row29218Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box29218_1_start : Option (Grid 12) := box29218_1_startRows.map Grid.ofRows
private theorem box29218_1_start_eq : (some (angleStart row29218Pattern row29218Cuts (205265626766245, 206743370393976))) = box29218_1_start := by decide +kernel

private def box29218_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_1_start.bind (run row29218Orientation.signs 16 0x3210a8912190923032106185a8939273a39154813281a0419470217071407130))).map Grid.toRows)
private def box29218_1_gram0_run0 : Option (Grid 12) := box29218_1_gram0_run0Rows.map Grid.ofRows
private theorem box29218_1_gram0_run0_eq : (box29218_1_start.bind (run row29218Orientation.signs 16 0x3210a8912190923032106185a8939273a39154813281a0419470217071407130)) = box29218_1_gram0_run0 := by decide +kernel

private theorem box29218_1_gram0_run : box29218_1_start.bind (run row29218Orientation.signs 16 0x3210a8912190923032106185a8939273a39154813281a0419470217071407130) = box29218_1_gram0_run0 :=
  box29218_1_gram0_run0_eq

private def box29218_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29218Orientation.signs box29218_1_gram0_run0 0 0 2 3 (81054717413809) false).map Grid.toRows)
private def box29218_1_gram0_left : Option (Grid 12) := box29218_1_gram0_leftRows.map Grid.ofRows
private theorem box29218_1_gram0_left_eq : splitChild? row29218Orientation.signs box29218_1_gram0_run0 0 0 2 3 (81054717413809) false = box29218_1_gram0_left := by decide +kernel

private def box29218_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29218Orientation.signs box29218_1_gram0_run0 0 0 2 3 (81054717413809) true).map Grid.toRows)
private def box29218_1_gram0_right : Option (Grid 12) := box29218_1_gram0_rightRows.map Grid.ofRows
private theorem box29218_1_gram0_right_eq : splitChild? row29218Orientation.signs box29218_1_gram0_run0 0 0 2 3 (81054717413809) true = box29218_1_gram0_right := by decide +kernel

private def box29218_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_1_gram0_left.bind (run row29218Orientation.signs 32 0x50a4a584a084a864a85486548493a06250a1a281a841504194a0a84064a8a586a186a584a184a084a854a062a281a821a586a186a1846084a85464815481a821843061a8a586a584813280323281a8212183a281))).map Grid.toRows)
private def box29218_1_gram1_run0 : Option (Grid 12) := box29218_1_gram1_run0Rows.map Grid.ofRows
private theorem box29218_1_gram1_run0_eq : (box29218_1_gram0_left.bind (run row29218Orientation.signs 32 0x50a4a584a084a864a85486548493a06250a1a281a841504194a0a84064a8a586a186a584a184a084a854a062a281a821a586a186a1846084a85464815481a821843061a8a586a584813280323281a8212183a281)) = box29218_1_gram1_run0 := by decide +kernel

private def box29218_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_1_gram1_run0.bind (run row29218Orientation.signs 10 0x50a4a584a084a864a85486548493a06250a1a281))).map Grid.toRows)
private def box29218_1_gram1_run32 : Option (Grid 12) := box29218_1_gram1_run32Rows.map Grid.ofRows
private theorem box29218_1_gram1_run32_eq : (box29218_1_gram1_run0.bind (run row29218Orientation.signs 10 0x50a4a584a084a864a85486548493a06250a1a281)) = box29218_1_gram1_run32 := by decide +kernel

private theorem box29218_1_gram1_run : box29218_1_gram0_left.bind (run row29218Orientation.signs 42 0x50a4a584a084a864a85486548493a06250a1a281a841504194a0a84064a8a586a186a584a184a084a854a062a281a821a586a186a1846084a85464815481a821843061a8a586a584813280323281a8212183a281) = box29218_1_gram1_run32 :=
  run_from_eq row29218Orientation.signs 32 10 0x50a4a584a084a864a85486548493a06250a1a281a841504194a0a84064a8a586a186a584a184a084a854a062a281a821a586a186a1846084a85464815481a821843061a8a586a584813280323281a8212183a281 box29218_1_gram1_run0_eq (box29218_1_gram1_run32_eq)

def box29218_1_gram1 : Tree 12 := .close 42 0x50a4a584a084a864a85486548493a06250a1a281a841504194a0a84064a8a586a186a584a184a084a854a062a281a821a586a186a1846084a85464815481a821843061a8a586a584813280323281a8212183a281
private theorem box29218_1_gram1_checked : box29218_1_gram1.checkToFrom row29218Orientation.signs (fun _ => false) box29218_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box29218_1_gram1_run (by decide +kernel)

private def box29218_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29218_1_gram0_right.bind (run row29218Orientation.signs 20 0x81a6a184a854849394a0a840a586a0628032a291a0919281a82160212130321061a89273a2912130))).map Grid.toRows)
private def box29218_1_gram2_run0 : Option (Grid 12) := box29218_1_gram2_run0Rows.map Grid.ofRows
private theorem box29218_1_gram2_run0_eq : (box29218_1_gram0_right.bind (run row29218Orientation.signs 20 0x81a6a184a854849394a0a840a586a0628032a291a0919281a82160212130321061a89273a2912130)) = box29218_1_gram2_run0 := by decide +kernel

private theorem box29218_1_gram2_run : box29218_1_gram0_right.bind (run row29218Orientation.signs 20 0x81a6a184a854849394a0a840a586a0628032a291a0919281a82160212130321061a89273a2912130) = box29218_1_gram2_run0 :=
  box29218_1_gram2_run0_eq

def box29218_1_gram2 : Tree 12 := .close 20 0x81a6a184a854849394a0a840a586a0628032a291a0919281a82160212130321061a89273a2912130
private theorem box29218_1_gram2_checked : box29218_1_gram2.checkToFrom row29218Orientation.signs (fun _ => false) box29218_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box29218_1_gram2_run (by decide +kernel)

def box29218_1_gram0 : Tree 12 := .split 16 0x3210a8912190923032106185a8939273a39154813281a0419470217071407130 2 3 (81054717413809) box29218_1_gram1 box29218_1_gram2
private theorem box29218_1_gram0_checked : box29218_1_gram0.checkToFrom row29218Orientation.signs (fun _ => false) box29218_1_start = true :=
  Tree.checkToFrom_split_eq box29218_1_gram0_run box29218_1_gram0_left_eq box29218_1_gram0_right_eq box29218_1_gram1_checked box29218_1_gram2_checked

def box29218_1 : CoherenceTree 12 := .box box29218_1_gram0

theorem box29218_1_checked : box29218_1.withAngles row29218Pattern row29218Orientation.signs row29218Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29218Pattern) (s := row29218Orientation.signs) (cuts := row29218Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box29218_1_gram0)
    box29218_1_start_eq box29218_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
