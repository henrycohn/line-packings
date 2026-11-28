module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1691_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_28_gram1692_run0 : Option (Grid 12) := box27686_28_gram1692_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1692_run0_eq : (box27686_28_gram1691_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_28_gram1692_run0 := by decide +kernel

private theorem box27686_28_gram1692_run : box27686_28_gram1691_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_28_gram1692_run0 :=
  box27686_28_gram1692_run0_eq

private def box27686_28_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1692_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1692_left : Option (Grid 12) := box27686_28_gram1692_leftRows.map Grid.ofRows
private theorem box27686_28_gram1692_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1692_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1692_left := by decide +kernel

private def box27686_28_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1692_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1692_right : Option (Grid 12) := box27686_28_gram1692_rightRows.map Grid.ofRows
private theorem box27686_28_gram1692_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1692_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1692_right := by decide +kernel

private def box27686_28_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1692_left.bind (run row27686Orientation.signs 13 0x984084a0403184a743a7a0738073a07287a175a1a47163717031))).map Grid.toRows)
private def box27686_28_gram1693_run0 : Option (Grid 12) := box27686_28_gram1693_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1693_run0_eq : (box27686_28_gram1692_left.bind (run row27686Orientation.signs 13 0x984084a0403184a743a7a0738073a07287a175a1a47163717031)) = box27686_28_gram1693_run0 := by decide +kernel

private theorem box27686_28_gram1693_run : box27686_28_gram1692_left.bind (run row27686Orientation.signs 13 0x984084a0403184a743a7a0738073a07287a175a1a47163717031) = box27686_28_gram1693_run0 :=
  box27686_28_gram1693_run0_eq

private def box27686_28_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1693_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram1693_left : Option (Grid 12) := box27686_28_gram1693_leftRows.map Grid.ofRows
private theorem box27686_28_gram1693_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1693_run0 0 0 3 7 (85645644171039) false = box27686_28_gram1693_left := by decide +kernel

private def box27686_28_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1693_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram1693_right : Option (Grid 12) := box27686_28_gram1693_rightRows.map Grid.ofRows
private theorem box27686_28_gram1693_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1693_run0 0 0 3 7 (85645644171039) true = box27686_28_gram1693_right := by decide +kernel

private def box27686_28_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1693_left.bind (run row27686Orientation.signs 11 0x81932173914363723270765363725371437170313270))).map Grid.toRows)
private def box27686_28_gram1694_run0 : Option (Grid 12) := box27686_28_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1694_run0_eq : (box27686_28_gram1693_left.bind (run row27686Orientation.signs 11 0x81932173914363723270765363725371437170313270)) = box27686_28_gram1694_run0 := by decide +kernel

private theorem box27686_28_gram1694_run : box27686_28_gram1693_left.bind (run row27686Orientation.signs 11 0x81932173914363723270765363725371437170313270) = box27686_28_gram1694_run0 :=
  box27686_28_gram1694_run0_eq

private def box27686_28_gram1694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1694_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1694_left : Option (Grid 12) := box27686_28_gram1694_leftRows.map Grid.ofRows
private theorem box27686_28_gram1694_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1694_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1694_left := by decide +kernel

private def box27686_28_gram1694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1694_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1694_right : Option (Grid 12) := box27686_28_gram1694_rightRows.map Grid.ofRows
private theorem box27686_28_gram1694_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1694_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1694_right := by decide +kernel

private def box27686_28_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1694_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783867382738073635287a184a17621a940984061a5849381935273a65376539143635253714031984043a7a675a9835273a073807387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1695_run0 : Option (Grid 12) := box27686_28_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1695_run0_eq : (box27686_28_gram1694_left.bind (run row27686Orientation.signs 32 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783867382738073635287a184a17621a940984061a5849381935273a65376539143635253714031984043a7a675a9835273a073807387a175a184a154a1a471a371)) = box27686_28_gram1695_run0 := by decide +kernel

private def box27686_28_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1695_run0.bind (run row27686Orientation.signs 18 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783))).map Grid.toRows)
private def box27686_28_gram1695_run32 : Option (Grid 12) := box27686_28_gram1695_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1695_run32_eq : (box27686_28_gram1695_run0.bind (run row27686Orientation.signs 18 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783)) = box27686_28_gram1695_run32 := by decide +kernel

private theorem box27686_28_gram1695_run : box27686_28_gram1694_left.bind (run row27686Orientation.signs 50 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783867382738073635287a184a17621a940984061a5849381935273a65376539143635253714031984043a7a675a9835273a073807387a175a184a154a1a471a371) = box27686_28_gram1695_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783867382738073635287a184a17621a940984061a5849381935273a65376539143635253714031984043a7a675a9835273a073807387a175a184a154a1a471a371 box27686_28_gram1695_run0_eq (box27686_28_gram1695_run32_eq)

def box27686_28_gram1695 : Tree 12 := .close 50 0x8621618086b960a996b898b69675617560729671867195417621984096b8617591749783867382738073635287a184a17621a940984061a5849381935273a65376539143635253714031984043a7a675a9835273a073807387a175a184a154a1a471a371
private theorem box27686_28_gram1695_checked : box27686_28_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1694_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1695_run (by decide +kernel)

private def box27686_28_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1694_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186719571762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a787a35273a07375a184a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1696_run0 : Option (Grid 12) := box27686_28_gram1696_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1696_run0_eq : (box27686_28_gram1694_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186719571762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a787a35273a07375a184a154a1a471a371)) = box27686_28_gram1696_run0 := by decide +kernel

private def box27686_28_gram1696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1696_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_28_gram1696_run32 : Option (Grid 12) := box27686_28_gram1696_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1696_run32_eq : (box27686_28_gram1696_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_28_gram1696_run32 := by decide +kernel

private theorem box27686_28_gram1696_run : box27686_28_gram1694_right.bind (run row27686Orientation.signs 36 0x86b996b898b69675967186719571762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a787a35273a07375a184a154a1a471a371) = box27686_28_gram1696_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b69675967186719571762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a787a35273a07375a184a154a1a471a371 box27686_28_gram1696_run0_eq (box27686_28_gram1696_run32_eq)

def box27686_28_gram1696 : Tree 12 := .close 36 0x86b996b898b69675967186719571762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a787a35273a07375a184a154a1a471a371
private theorem box27686_28_gram1696_checked : box27686_28_gram1696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1694_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1696_run (by decide +kernel)

def box27686_28_gram1694 : Tree 12 := .split 11 0x81932173914363723270765363725371437170313270 1 10 (102052188505405) box27686_28_gram1695 box27686_28_gram1696
private theorem box27686_28_gram1694_checked : box27686_28_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1693_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1694_run box27686_28_gram1694_left_eq box27686_28_gram1694_right_eq box27686_28_gram1695_checked box27686_28_gram1696_checked

private def box27686_28_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1693_right.bind (run row27686Orientation.signs 11 0x637276536372984084a0217380733270537143717031))).map Grid.toRows)
private def box27686_28_gram1697_run0 : Option (Grid 12) := box27686_28_gram1697_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1697_run0_eq : (box27686_28_gram1693_right.bind (run row27686Orientation.signs 11 0x637276536372984084a0217380733270537143717031)) = box27686_28_gram1697_run0 := by decide +kernel

private theorem box27686_28_gram1697_run : box27686_28_gram1693_right.bind (run row27686Orientation.signs 11 0x637276536372984084a0217380733270537143717031) = box27686_28_gram1697_run0 :=
  box27686_28_gram1697_run0_eq

private def box27686_28_gram1697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1697_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1697_left : Option (Grid 12) := box27686_28_gram1697_leftRows.map Grid.ofRows
private theorem box27686_28_gram1697_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1697_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1697_left := by decide +kernel

private def box27686_28_gram1697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1697_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1697_right : Option (Grid 12) := box27686_28_gram1697_rightRows.map Grid.ofRows
private theorem box27686_28_gram1697_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1697_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1697_right := by decide +kernel

private def box27686_28_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1697_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896756175967186717621984061759783807387a19541762184a0984061a584938193a6537653914363525371403184a043a75273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1698_run0 : Option (Grid 12) := box27686_28_gram1698_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1698_run0_eq : (box27686_28_gram1697_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b896756175967186717621984061759783807387a19541762184a0984061a584938193a6537653914363525371403184a043a75273a073807387a175a154a1a471a371)) = box27686_28_gram1698_run0 := by decide +kernel

private def box27686_28_gram1698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1698_run0.bind (run row27686Orientation.signs 6 0x70627681608186b996b89675))).map Grid.toRows)
private def box27686_28_gram1698_run32 : Option (Grid 12) := box27686_28_gram1698_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1698_run32_eq : (box27686_28_gram1698_run0.bind (run row27686Orientation.signs 6 0x70627681608186b996b89675)) = box27686_28_gram1698_run32 := by decide +kernel

private theorem box27686_28_gram1698_run : box27686_28_gram1697_left.bind (run row27686Orientation.signs 38 0x70627681608186b996b896756175967186717621984061759783807387a19541762184a0984061a584938193a6537653914363525371403184a043a75273a073807387a175a154a1a471a371) = box27686_28_gram1698_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x70627681608186b996b896756175967186717621984061759783807387a19541762184a0984061a584938193a6537653914363525371403184a043a75273a073807387a175a154a1a471a371 box27686_28_gram1698_run0_eq (box27686_28_gram1698_run32_eq)

def box27686_28_gram1698 : Tree 12 := .close 38 0x70627681608186b996b896756175967186717621984061759783807387a19541762184a0984061a584938193a6537653914363525371403184a043a75273a073807387a175a154a1a471a371
private theorem box27686_28_gram1698_checked : box27686_28_gram1698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1697_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1698_run (by decide +kernel)

private def box27686_28_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1697_right.bind (run row27686Orientation.signs 31 0x826186b996b896756175978386717621617598a395417621a94061a581938273a6537653914363525371403143a787a3a9835273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1699_run0 : Option (Grid 12) := box27686_28_gram1699_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1699_run0_eq : (box27686_28_gram1697_right.bind (run row27686Orientation.signs 31 0x826186b996b896756175978386717621617598a395417621a94061a581938273a6537653914363525371403143a787a3a9835273a07375a154a1a471a371)) = box27686_28_gram1699_run0 := by decide +kernel

private theorem box27686_28_gram1699_run : box27686_28_gram1697_right.bind (run row27686Orientation.signs 31 0x826186b996b896756175978386717621617598a395417621a94061a581938273a6537653914363525371403143a787a3a9835273a07375a154a1a471a371) = box27686_28_gram1699_run0 :=
  box27686_28_gram1699_run0_eq

def box27686_28_gram1699 : Tree 12 := .close 31 0x826186b996b896756175978386717621617598a395417621a94061a581938273a6537653914363525371403143a787a3a9835273a07375a154a1a471a371
private theorem box27686_28_gram1699_checked : box27686_28_gram1699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1697_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1699_run (by decide +kernel)

def box27686_28_gram1697 : Tree 12 := .split 11 0x637276536372984084a0217380733270537143717031 1 10 (102052188505405) box27686_28_gram1698 box27686_28_gram1699
private theorem box27686_28_gram1697_checked : box27686_28_gram1697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1693_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1697_run box27686_28_gram1697_left_eq box27686_28_gram1697_right_eq box27686_28_gram1698_checked box27686_28_gram1699_checked

def box27686_28_gram1693 : Tree 12 := .split 13 0x984084a0403184a743a7a0738073a07287a175a1a47163717031 3 7 (85645644171039) box27686_28_gram1694 box27686_28_gram1697
private theorem box27686_28_gram1693_checked : box27686_28_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1692_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1693_run box27686_28_gram1693_left_eq box27686_28_gram1693_right_eq box27686_28_gram1694_checked box27686_28_gram1697_checked

private def box27686_28_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1692_right.bind (run row27686Orientation.signs 4 0x765175a1a4717031))).map Grid.toRows)
private def box27686_28_gram1700_run0 : Option (Grid 12) := box27686_28_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1700_run0_eq : (box27686_28_gram1692_right.bind (run row27686Orientation.signs 4 0x765175a1a4717031)) = box27686_28_gram1700_run0 := by decide +kernel

private theorem box27686_28_gram1700_run : box27686_28_gram1692_right.bind (run row27686Orientation.signs 4 0x765175a1a4717031) = box27686_28_gram1700_run0 :=
  box27686_28_gram1700_run0_eq

private def box27686_28_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1700_run0 0 0 3 7 (85645644171039) false).map Grid.toRows)
private def box27686_28_gram1700_left : Option (Grid 12) := box27686_28_gram1700_leftRows.map Grid.ofRows
private theorem box27686_28_gram1700_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1700_run0 0 0 3 7 (85645644171039) false = box27686_28_gram1700_left := by decide +kernel

private def box27686_28_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1700_run0 0 0 3 7 (85645644171039) true).map Grid.toRows)
private def box27686_28_gram1700_right : Option (Grid 12) := box27686_28_gram1700_rightRows.map Grid.ofRows
private theorem box27686_28_gram1700_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1700_run0 0 0 3 7 (85645644171039) true = box27686_28_gram1700_right := by decide +kernel

private def box27686_28_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1700_left.bind (run row27686Orientation.signs 29 0x61758173807387a176216175817387a176216175817387a1762161a52173a6537653914363525031327043a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_28_gram1701_run0 : Option (Grid 12) := box27686_28_gram1701_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1701_run0_eq : (box27686_28_gram1700_left.bind (run row27686Orientation.signs 29 0x61758173807387a176216175817387a176216175817387a1762161a52173a6537653914363525031327043a787a352736372a371537170313270)) = box27686_28_gram1701_run0 := by decide +kernel

private theorem box27686_28_gram1701_run : box27686_28_gram1700_left.bind (run row27686Orientation.signs 29 0x61758173807387a176216175817387a176216175817387a1762161a52173a6537653914363525031327043a787a352736372a371537170313270) = box27686_28_gram1701_run0 :=
  box27686_28_gram1701_run0_eq

private def box27686_28_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1701_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1701_left : Option (Grid 12) := box27686_28_gram1701_leftRows.map Grid.ofRows
private theorem box27686_28_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1701_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1701_left := by decide +kernel

private def box27686_28_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1701_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1701_right : Option (Grid 12) := box27686_28_gram1701_rightRows.map Grid.ofRows
private theorem box27686_28_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1701_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1701_right := by decide +kernel

private def box27686_28_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1701_left.bind (run row27686Orientation.signs 30 0x826186b996b898b66175967186717621984096b8617597838273975387a184a186715371405195417621983084a7617581738073507387a175a154a1))).map Grid.toRows)
private def box27686_28_gram1702_run0 : Option (Grid 12) := box27686_28_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1702_run0_eq : (box27686_28_gram1701_left.bind (run row27686Orientation.signs 30 0x826186b996b898b66175967186717621984096b8617597838273975387a184a186715371405195417621983084a7617581738073507387a175a154a1)) = box27686_28_gram1702_run0 := by decide +kernel

private theorem box27686_28_gram1702_run : box27686_28_gram1701_left.bind (run row27686Orientation.signs 30 0x826186b996b898b66175967186717621984096b8617597838273975387a184a186715371405195417621983084a7617581738073507387a175a154a1) = box27686_28_gram1702_run0 :=
  box27686_28_gram1702_run0_eq

def box27686_28_gram1702 : Tree 12 := .close 30 0x826186b996b898b66175967186717621984096b8617597838273975387a184a186715371405195417621983084a7617581738073507387a175a154a1
private theorem box27686_28_gram1702_checked : box27686_28_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1701_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1702_run (by decide +kernel)

private def box27686_28_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1701_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867195417621984096b898b6967561759783817380739753914387a184a186715371405195417621983096b884a743a7617581738073507387a175a154a18671a471a37176219830))).map Grid.toRows)
private def box27686_28_gram1703_run0 : Option (Grid 12) := box27686_28_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1703_run0_eq : (box27686_28_gram1701_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867195417621984096b898b6967561759783817380739753914387a184a186715371405195417621983096b884a743a7617581738073507387a175a154a18671a471a37176219830)) = box27686_28_gram1703_run0 := by decide +kernel

private def box27686_28_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1703_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967597838671954176219840))).map Grid.toRows)
private def box27686_28_gram1703_run32 : Option (Grid 12) := box27686_28_gram1703_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1703_run32_eq : (box27686_28_gram1703_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967597838671954176219840)) = box27686_28_gram1703_run32 := by decide +kernel

private theorem box27686_28_gram1703_run : box27686_28_gram1701_right.bind (run row27686Orientation.signs 41 0x86b996b898b696759783867195417621984096b898b6967561759783817380739753914387a184a186715371405195417621983096b884a743a7617581738073507387a175a154a18671a471a37176219830) = box27686_28_gram1703_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696759783867195417621984096b898b6967561759783817380739753914387a184a186715371405195417621983096b884a743a7617581738073507387a175a154a18671a471a37176219830 box27686_28_gram1703_run0_eq (box27686_28_gram1703_run32_eq)

def box27686_28_gram1703 : Tree 12 := .close 41 0x86b996b898b696759783867195417621984096b898b6967561759783817380739753914387a184a186715371405195417621983096b884a743a7617581738073507387a175a154a18671a471a37176219830
private theorem box27686_28_gram1703_checked : box27686_28_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1701_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1703_run (by decide +kernel)

def box27686_28_gram1701 : Tree 12 := .split 29 0x61758173807387a176216175817387a176216175817387a1762161a52173a6537653914363525031327043a787a352736372a371537170313270 1 10 (102052188505405) box27686_28_gram1702 box27686_28_gram1703
private theorem box27686_28_gram1701_checked : box27686_28_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1700_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1701_run box27686_28_gram1701_left_eq box27686_28_gram1701_right_eq box27686_28_gram1702_checked box27686_28_gram1703_checked

private def box27686_28_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1700_right.bind (run row27686Orientation.signs 6 0x217363728471327053717031))).map Grid.toRows)
private def box27686_28_gram1704_run0 : Option (Grid 12) := box27686_28_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1704_run0_eq : (box27686_28_gram1700_right.bind (run row27686Orientation.signs 6 0x217363728471327053717031)) = box27686_28_gram1704_run0 := by decide +kernel

private theorem box27686_28_gram1704_run : box27686_28_gram1700_right.bind (run row27686Orientation.signs 6 0x217363728471327053717031) = box27686_28_gram1704_run0 :=
  box27686_28_gram1704_run0_eq

private def box27686_28_gram1704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1704_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1704_left : Option (Grid 12) := box27686_28_gram1704_leftRows.map Grid.ofRows
private theorem box27686_28_gram1704_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1704_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1704_left := by decide +kernel

private def box27686_28_gram1704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1704_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1704_right : Option (Grid 12) := box27686_28_gram1704_rightRows.map Grid.ofRows
private theorem box27686_28_gram1704_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1704_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1704_right := by decide +kernel

private def box27686_28_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1704_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b86175978384a18671762184a0617581738073975387a14051954150317621983061a5817380735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1705_run0 : Option (Grid 12) := box27686_28_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1705_run0_eq : (box27686_28_gram1704_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b86175978384a18671762184a0617581738073975387a14051954150317621983061a5817380735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371)) = box27686_28_gram1705_run0 := by decide +kernel

private def box27686_28_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1705_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b898b66175967186717621984096b86175978384a1))).map Grid.toRows)
private def box27686_28_gram1705_run32 : Option (Grid 12) := box27686_28_gram1705_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1705_run32_eq : (box27686_28_gram1705_run0.bind (run row27686Orientation.signs 15 0x70627681608186b996b898b66175967186717621984096b86175978384a1)) = box27686_28_gram1705_run32 := by decide +kernel

private theorem box27686_28_gram1705_run : box27686_28_gram1704_left.bind (run row27686Orientation.signs 47 0x70627681608186b996b898b66175967186717621984096b86175978384a18671762184a0617581738073975387a14051954150317621983061a5817380735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371) = box27686_28_gram1705_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x70627681608186b996b898b66175967186717621984096b86175978384a18671762184a0617581738073975387a14051954150317621983061a5817380735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371 box27686_28_gram1705_run0_eq (box27686_28_gram1705_run32_eq)

def box27686_28_gram1705 : Tree 12 := .close 47 0x70627681608186b996b898b66175967186717621984096b86175978384a18671762184a0617581738073975387a14051954150317621983061a5817380735073a65376539143635287a1537143a752738173a07387a175a154a1a471a371
private theorem box27686_28_gram1705_checked : box27686_28_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1704_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1705_run (by decide +kernel)

private def box27686_28_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1704_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a1967186717621984096b8617597838173807387a184a18671762184a061758173975387a14051954150317621983061a5817380735073a653765391436352537143a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1706_run0 : Option (Grid 12) := box27686_28_gram1706_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1706_run0_eq : (box27686_28_gram1704_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a1967186717621984096b8617597838173807387a184a18671762184a061758173975387a14051954150317621983061a5817380735073a653765391436352537143a787a35273a07375a154a1a471a371)) = box27686_28_gram1706_run0 := by decide +kernel

private def box27686_28_gram1706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1706_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b66175827387a1967186717621984096b8617597838173))).map Grid.toRows)
private def box27686_28_gram1706_run32 : Option (Grid 12) := box27686_28_gram1706_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1706_run32_eq : (box27686_28_gram1706_run0.bind (run row27686Orientation.signs 15 0x826186b996b898b66175827387a1967186717621984096b8617597838173)) = box27686_28_gram1706_run32 := by decide +kernel

private theorem box27686_28_gram1706_run : box27686_28_gram1704_right.bind (run row27686Orientation.signs 47 0x826186b996b898b66175827387a1967186717621984096b8617597838173807387a184a18671762184a061758173975387a14051954150317621983061a5817380735073a653765391436352537143a787a35273a07375a154a1a471a371) = box27686_28_gram1706_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b898b66175827387a1967186717621984096b8617597838173807387a184a18671762184a061758173975387a14051954150317621983061a5817380735073a653765391436352537143a787a35273a07375a154a1a471a371 box27686_28_gram1706_run0_eq (box27686_28_gram1706_run32_eq)

def box27686_28_gram1706 : Tree 12 := .close 47 0x826186b996b898b66175827387a1967186717621984096b8617597838173807387a184a18671762184a061758173975387a14051954150317621983061a5817380735073a653765391436352537143a787a35273a07375a154a1a471a371
private theorem box27686_28_gram1706_checked : box27686_28_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1704_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1706_run (by decide +kernel)

def box27686_28_gram1704 : Tree 12 := .split 6 0x217363728471327053717031 1 10 (102052188505405) box27686_28_gram1705 box27686_28_gram1706
private theorem box27686_28_gram1704_checked : box27686_28_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1700_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1704_run box27686_28_gram1704_left_eq box27686_28_gram1704_right_eq box27686_28_gram1705_checked box27686_28_gram1706_checked

def box27686_28_gram1700 : Tree 12 := .split 4 0x765175a1a4717031 3 7 (85645644171039) box27686_28_gram1701 box27686_28_gram1704
private theorem box27686_28_gram1700_checked : box27686_28_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1692_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1700_run box27686_28_gram1700_left_eq box27686_28_gram1700_right_eq box27686_28_gram1701_checked box27686_28_gram1704_checked

def box27686_28_gram1692 : Tree 12 := .split 2 0x87a3a371 1 7 (-39887057426491) box27686_28_gram1693 box27686_28_gram1700
theorem box27686_28_gram1692_checked : box27686_28_gram1692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1691_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1692_run box27686_28_gram1692_left_eq box27686_28_gram1692_right_eq box27686_28_gram1693_checked box27686_28_gram1700_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
