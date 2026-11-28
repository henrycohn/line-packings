module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_0_gram696_run : box27686_0_gram670_right.bind (run row27686Orientation.signs 0 0x0) = box27686_0_gram670_right :=
  run_from_zero row27686Orientation.signs 0 box27686_0_gram670_right

private def box27686_0_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram670_right 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram696_left : Option (Grid 12) := box27686_0_gram696_leftRows.map Grid.ofRows
private theorem box27686_0_gram696_left_eq : splitChild? row27686Orientation.signs box27686_0_gram670_right 0 0 1 7 (-37405218451169) false = box27686_0_gram696_left := by decide +kernel

private def box27686_0_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram670_right 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram696_right : Option (Grid 12) := box27686_0_gram696_rightRows.map Grid.ofRows
private theorem box27686_0_gram696_right_eq : splitChild? row27686Orientation.signs box27686_0_gram670_right 0 0 1 7 (-37405218451169) true = box27686_0_gram696_right := by decide +kernel

private def box27686_0_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram696_left.bind (run row27686Orientation.signs 1 0x9541))).map Grid.toRows)
private def box27686_0_gram697_run0 : Option (Grid 12) := box27686_0_gram697_run0Rows.map Grid.ofRows
private theorem box27686_0_gram697_run0_eq : (box27686_0_gram696_left.bind (run row27686Orientation.signs 1 0x9541)) = box27686_0_gram697_run0 := by decide +kernel

private theorem box27686_0_gram697_run : box27686_0_gram696_left.bind (run row27686Orientation.signs 1 0x9541) = box27686_0_gram697_run0 :=
  box27686_0_gram697_run0_eq

private def box27686_0_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram697_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram697_left : Option (Grid 12) := box27686_0_gram697_leftRows.map Grid.ofRows
private theorem box27686_0_gram697_left_eq : splitChild? row27686Orientation.signs box27686_0_gram697_run0 0 0 1 10 (132586579960203) false = box27686_0_gram697_left := by decide +kernel

private def box27686_0_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram697_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram697_right : Option (Grid 12) := box27686_0_gram697_rightRows.map Grid.ofRows
private theorem box27686_0_gram697_right_eq : splitChild? row27686Orientation.signs box27686_0_gram697_run0 0 0 1 10 (132586579960203) true = box27686_0_gram697_right := by decide +kernel

private def box27686_0_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram697_left.bind (run row27686Orientation.signs 3 0x75a1a471a941))).map Grid.toRows)
private def box27686_0_gram698_run0 : Option (Grid 12) := box27686_0_gram698_run0Rows.map Grid.ofRows
private theorem box27686_0_gram698_run0_eq : (box27686_0_gram697_left.bind (run row27686Orientation.signs 3 0x75a1a471a941)) = box27686_0_gram698_run0 := by decide +kernel

private theorem box27686_0_gram698_run : box27686_0_gram697_left.bind (run row27686Orientation.signs 3 0x75a1a471a941) = box27686_0_gram698_run0 :=
  box27686_0_gram698_run0_eq

private def box27686_0_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram698_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram698_left : Option (Grid 12) := box27686_0_gram698_leftRows.map Grid.ofRows
private theorem box27686_0_gram698_left_eq : splitChild? row27686Orientation.signs box27686_0_gram698_run0 0 0 3 7 (94562037123801) false = box27686_0_gram698_left := by decide +kernel

private def box27686_0_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram698_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram698_right : Option (Grid 12) := box27686_0_gram698_rightRows.map Grid.ofRows
private theorem box27686_0_gram698_right_eq : splitChild? row27686Orientation.signs box27686_0_gram698_run0 0 0 3 7 (94562037123801) true = box27686_0_gram698_right := by decide +kernel

private def box27686_0_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram698_left.bind (run row27686Orientation.signs 5 0x4031923043a787a3a371))).map Grid.toRows)
private def box27686_0_gram699_run0 : Option (Grid 12) := box27686_0_gram699_run0Rows.map Grid.ofRows
private theorem box27686_0_gram699_run0_eq : (box27686_0_gram698_left.bind (run row27686Orientation.signs 5 0x4031923043a787a3a371)) = box27686_0_gram699_run0 := by decide +kernel

private theorem box27686_0_gram699_run : box27686_0_gram698_left.bind (run row27686Orientation.signs 5 0x4031923043a787a3a371) = box27686_0_gram699_run0 :=
  box27686_0_gram699_run0_eq

private def box27686_0_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram699_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram699_left : Option (Grid 12) := box27686_0_gram699_leftRows.map Grid.ofRows
private theorem box27686_0_gram699_left_eq : splitChild? row27686Orientation.signs box27686_0_gram699_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram699_left := by decide +kernel

private def box27686_0_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram699_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram699_right : Option (Grid 12) := box27686_0_gram699_rightRows.map Grid.ofRows
private theorem box27686_0_gram699_right_eq : splitChild? row27686Orientation.signs box27686_0_gram699_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram699_right := by decide +kernel

private def box27686_0_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram699_left.bind (run row27686Orientation.signs 32 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174819397839173807387a1874184a091748493819397838073984387a18471403198a084a08490a940984084a787a38493a07380739143a072a471a37143717031))).map Grid.toRows)
private def box27686_0_gram700_run0 : Option (Grid 12) := box27686_0_gram700_run0Rows.map Grid.ofRows
private theorem box27686_0_gram700_run0_eq : (box27686_0_gram699_left.bind (run row27686Orientation.signs 32 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174819397839173807387a1874184a091748493819397838073984387a18471403198a084a08490a940984084a787a38493a07380739143a072a471a37143717031)) = box27686_0_gram700_run0 := by decide +kernel

private def box27686_0_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram700_run0.bind (run row27686Orientation.signs 18 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174))).map Grid.toRows)
private def box27686_0_gram700_run32 : Option (Grid 12) := box27686_0_gram700_run32Rows.map Grid.ofRows
private theorem box27686_0_gram700_run32_eq : (box27686_0_gram700_run0.bind (run row27686Orientation.signs 18 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174)) = box27686_0_gram700_run32 := by decide +kernel

private theorem box27686_0_gram700_run : box27686_0_gram699_left.bind (run row27686Orientation.signs 50 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174819397839173807387a1874184a091748493819397838073984387a18471403198a084a08490a940984084a787a38493a07380739143a072a471a37143717031) = box27686_0_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174819397839173807387a1874184a091748493819397838073984387a18471403198a084a08490a940984084a787a38493a07380739143a072a471a37143717031 box27686_0_gram700_run0_eq (box27686_0_gram700_run32_eq)

def box27686_0_gram700 : Tree 12 := .close 50 0x91a881a7a184a974917481939783917387a1874197318490a980a480984084a7a4879174819397839173807387a1874184a091748493819397838073984387a18471403198a084a08490a940984084a787a38493a07380739143a072a471a37143717031
private theorem box27686_0_gram700_checked : box27686_0_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram699_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram700_run (by decide +kernel)

private def box27686_0_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram699_right.bind (run row27686Orientation.signs 32 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783807387a18193917398409174978387a184a092a084938193a983a273527321739143403198a03270a94043a7a0738073a07287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_0_gram701_run0 : Option (Grid 12) := box27686_0_gram701_run0Rows.map Grid.ofRows
private theorem box27686_0_gram701_run0_eq : (box27686_0_gram699_right.bind (run row27686Orientation.signs 32 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783807387a18193917398409174978387a184a092a084938193a983a273527321739143403198a03270a94043a7a0738073a07287a175a1a471a371537143717031)) = box27686_0_gram701_run0 := by decide +kernel

private def box27686_0_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram701_run0.bind (run row27686Orientation.signs 21 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783))).map Grid.toRows)
private def box27686_0_gram701_run32 : Option (Grid 12) := box27686_0_gram701_run32Rows.map Grid.ofRows
private theorem box27686_0_gram701_run32_eq : (box27686_0_gram701_run0.bind (run row27686Orientation.signs 21 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783)) = box27686_0_gram701_run32 := by decide +kernel

private theorem box27686_0_gram701_run : box27686_0_gram699_right.bind (run row27686Orientation.signs 53 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783807387a18193917398409174978387a184a092a084938193a983a273527321739143403198a03270a94043a7a0738073a07287a175a1a471a371537143717031) = box27686_0_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783807387a18193917398409174978387a184a092a084938193a983a273527321739143403198a03270a94043a7a0738073a07287a175a1a471a371537143717031 box27686_0_gram701_run0_eq (box27686_0_gram701_run32_eq)

def box27686_0_gram701 : Tree 12 := .close 53 0x2165618286b982a78273967287a1874192a08490a9809840819391737692967284719731903191749783807387a18193917398409174978387a184a092a084938193a983a273527321739143403198a03270a94043a7a0738073a07287a175a1a471a371537143717031
private theorem box27686_0_gram701_checked : box27686_0_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram699_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram701_run (by decide +kernel)

def box27686_0_gram699 : Tree 12 := .split 5 0x4031923043a787a3a371 1 7 (-49302888639799) box27686_0_gram700 box27686_0_gram701
private theorem box27686_0_gram699_checked : box27686_0_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram699_run box27686_0_gram699_left_eq box27686_0_gram699_right_eq box27686_0_gram700_checked box27686_0_gram701_checked

private def box27686_0_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram698_right.bind (run row27686Orientation.signs 4 0xa051923050737031))).map Grid.toRows)
private def box27686_0_gram702_run0 : Option (Grid 12) := box27686_0_gram702_run0Rows.map Grid.ofRows
private theorem box27686_0_gram702_run0_eq : (box27686_0_gram698_right.bind (run row27686Orientation.signs 4 0xa051923050737031)) = box27686_0_gram702_run0 := by decide +kernel

private theorem box27686_0_gram702_run : box27686_0_gram698_right.bind (run row27686Orientation.signs 4 0xa051923050737031) = box27686_0_gram702_run0 :=
  box27686_0_gram702_run0_eq

private def box27686_0_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram702_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram702_left : Option (Grid 12) := box27686_0_gram702_leftRows.map Grid.ofRows
private theorem box27686_0_gram702_left_eq : splitChild? row27686Orientation.signs box27686_0_gram702_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram702_left := by decide +kernel

private def box27686_0_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram702_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram702_right : Option (Grid 12) := box27686_0_gram702_rightRows.map Grid.ofRows
private theorem box27686_0_gram702_right_eq : splitChild? row27686Orientation.signs box27686_0_gram702_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram702_right := by decide +kernel

private def box27686_0_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram702_left.bind (run row27686Orientation.signs 31 0xa78487a1874184a08490a480984081939173807387a184a084909174849381939783807387a1403198a0a940983087a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_0_gram703_run0 : Option (Grid 12) := box27686_0_gram703_run0Rows.map Grid.ofRows
private theorem box27686_0_gram703_run0_eq : (box27686_0_gram702_left.bind (run row27686Orientation.signs 31 0xa78487a1874184a08490a480984081939173807387a184a084909174849381939783807387a1403198a0a940983087a3a07380739143a471a37143717031)) = box27686_0_gram703_run0 := by decide +kernel

private theorem box27686_0_gram703_run : box27686_0_gram702_left.bind (run row27686Orientation.signs 31 0xa78487a1874184a08490a480984081939173807387a184a084909174849381939783807387a1403198a0a940983087a3a07380739143a471a37143717031) = box27686_0_gram703_run0 :=
  box27686_0_gram703_run0_eq

def box27686_0_gram703 : Tree 12 := .close 31 0xa78487a1874184a08490a480984081939173807387a184a084909174849381939783807387a1403198a0a940983087a3a07380739143a471a37143717031
private theorem box27686_0_gram703_checked : box27686_0_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram702_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram703_run (by decide +kernel)

private def box27686_0_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram702_right.bind (run row27686Orientation.signs 32 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0917497838073984387a1a2715031a940213084938193a98391435371403198a084a03270a94084a743a732a787a380a3a273a073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram704_run0 : Option (Grid 12) := box27686_0_gram704_run0Rows.map Grid.ofRows
private theorem box27686_0_gram704_run0_eq : (box27686_0_gram702_right.bind (run row27686Orientation.signs 32 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0917497838073984387a1a2715031a940213084938193a98391435371403198a084a03270a94084a743a732a787a380a3a273a073a07275a1a471a37143717031)) = box27686_0_gram704_run0 := by decide +kernel

private def box27686_0_gram704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram704_run0.bind (run row27686Orientation.signs 21 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0))).map Grid.toRows)
private def box27686_0_gram704_run32 : Option (Grid 12) := box27686_0_gram704_run32Rows.map Grid.ofRows
private theorem box27686_0_gram704_run32_eq : (box27686_0_gram704_run0.bind (run row27686Orientation.signs 21 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0)) = box27686_0_gram704_run32 := by decide +kernel

private theorem box27686_0_gram704_run : box27686_0_gram702_right.bind (run row27686Orientation.signs 53 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0917497838073984387a1a2715031a940213084938193a98391435371403198a084a03270a94084a743a732a787a380a3a273a073a07275a1a471a37143717031) = box27686_0_gram704_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0917497838073984387a1a2715031a940213084938193a98391435371403198a084a03270a94084a743a732a787a380a3a273a073a07275a1a471a37143717031 box27686_0_gram704_run0_eq (box27686_0_gram704_run32_eq)

def box27686_0_gram704 : Tree 12 := .close 53 0x706276516051618286b982a78273967287a1874192a08490a98098408193769296729731903184a092a0917497838073984387a1a2715031a940213084938193a98391435371403198a084a03270a94084a743a732a787a380a3a273a073a07275a1a471a37143717031
private theorem box27686_0_gram704_checked : box27686_0_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram702_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram704_run (by decide +kernel)

def box27686_0_gram702 : Tree 12 := .split 4 0xa051923050737031 1 7 (-49302888639799) box27686_0_gram703 box27686_0_gram704
private theorem box27686_0_gram702_checked : box27686_0_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram698_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram702_run box27686_0_gram702_left_eq box27686_0_gram702_right_eq box27686_0_gram703_checked box27686_0_gram704_checked

def box27686_0_gram698 : Tree 12 := .split 3 0x75a1a471a941 3 7 (94562037123801) box27686_0_gram699 box27686_0_gram702
private theorem box27686_0_gram698_checked : box27686_0_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram698_run box27686_0_gram698_left_eq box27686_0_gram698_right_eq box27686_0_gram699_checked box27686_0_gram702_checked

private def box27686_0_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram697_right.bind (run row27686Orientation.signs 6 0x43a742a761a5a273a471a371))).map Grid.toRows)
private def box27686_0_gram705_run0 : Option (Grid 12) := box27686_0_gram705_run0Rows.map Grid.ofRows
private theorem box27686_0_gram705_run0_eq : (box27686_0_gram697_right.bind (run row27686Orientation.signs 6 0x43a742a761a5a273a471a371)) = box27686_0_gram705_run0 := by decide +kernel

private theorem box27686_0_gram705_run : box27686_0_gram697_right.bind (run row27686Orientation.signs 6 0x43a742a761a5a273a471a371) = box27686_0_gram705_run0 :=
  box27686_0_gram705_run0_eq

private def box27686_0_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram705_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram705_left : Option (Grid 12) := box27686_0_gram705_leftRows.map Grid.ofRows
private theorem box27686_0_gram705_left_eq : splitChild? row27686Orientation.signs box27686_0_gram705_run0 0 0 3 7 (94562037123801) false = box27686_0_gram705_left := by decide +kernel

private def box27686_0_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram705_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram705_right : Option (Grid 12) := box27686_0_gram705_rightRows.map Grid.ofRows
private theorem box27686_0_gram705_right_eq : splitChild? row27686Orientation.signs box27686_0_gram705_run0 0 0 3 7 (94562037123801) true = box27686_0_gram705_right := by decide +kernel

private def box27686_0_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram705_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031))).map Grid.toRows)
private def box27686_0_gram706_run0 : Option (Grid 12) := box27686_0_gram706_run0Rows.map Grid.ofRows
private theorem box27686_0_gram706_run0_eq : (box27686_0_gram705_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031)) = box27686_0_gram706_run0 := by decide +kernel

private theorem box27686_0_gram706_run : box27686_0_gram705_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031) = box27686_0_gram706_run0 :=
  box27686_0_gram706_run0_eq

private def box27686_0_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram706_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram706_left : Option (Grid 12) := box27686_0_gram706_leftRows.map Grid.ofRows
private theorem box27686_0_gram706_left_eq : splitChild? row27686Orientation.signs box27686_0_gram706_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram706_left := by decide +kernel

private def box27686_0_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram706_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram706_right : Option (Grid 12) := box27686_0_gram706_rightRows.map Grid.ofRows
private theorem box27686_0_gram706_right_eq : splitChild? row27686Orientation.signs box27686_0_gram706_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram706_right := by decide +kernel

private def box27686_0_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram706_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130632043a7217487a38493a273a073a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_0_gram707_run0 : Option (Grid 12) := box27686_0_gram707_run0Rows.map Grid.ofRows
private theorem box27686_0_gram707_run0_eq : (box27686_0_gram706_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130632043a7217487a38493a273a073a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031)) = box27686_0_gram707_run0 := by decide +kernel

private def box27686_0_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram707_run0.bind (run row27686Orientation.signs 28 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130))).map Grid.toRows)
private def box27686_0_gram707_run32 : Option (Grid 12) := box27686_0_gram707_run32Rows.map Grid.ofRows
private theorem box27686_0_gram707_run32_eq : (box27686_0_gram707_run0.bind (run row27686Orientation.signs 28 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130)) = box27686_0_gram707_run32 := by decide +kernel

private theorem box27686_0_gram707_run : box27686_0_gram706_left.bind (run row27686Orientation.signs 60 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130632043a7217487a38493a273a073a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031) = box27686_0_gram707_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130632043a7217487a38493a273a073a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031 box27686_0_gram707_run0_eq (box27686_0_gram707_run32_eq)

def box27686_0_gram707 : Tree 12 := .close 60 0x63b8b39898b686a59675637585739543a671967195718741762198a084a061a587a384938193a98380739143a372a621a940984097402130632043a7217487a38493a273a073a37254715371427197314231403184a032709840213084a743a742a732a787a3a273a0738073a07275a1a471a37143717031
private theorem box27686_0_gram707_checked : box27686_0_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram707_run (by decide +kernel)

private def box27686_0_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram706_right.bind (run row27686Orientation.signs 14 0x312021a7a273a372a27132a0213032a721a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_0_gram708_run0 : Option (Grid 12) := box27686_0_gram708_run0Rows.map Grid.ofRows
private theorem box27686_0_gram708_run0_eq : (box27686_0_gram706_right.bind (run row27686Orientation.signs 14 0x312021a7a273a372a27132a0213032a721a7a273a073a072a3717031)) = box27686_0_gram708_run0 := by decide +kernel

private theorem box27686_0_gram708_run : box27686_0_gram706_right.bind (run row27686Orientation.signs 14 0x312021a7a273a372a27132a0213032a721a7a273a073a072a3717031) = box27686_0_gram708_run0 :=
  box27686_0_gram708_run0_eq

def box27686_0_gram708 : Tree 12 := .close 14 0x312021a7a273a372a27132a0213032a721a7a273a073a072a3717031
private theorem box27686_0_gram708_checked : box27686_0_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram706_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram708_run (by decide +kernel)

def box27686_0_gram706 : Tree 12 := .split 4 0x327032a7a3717031 1 7 (-49302888639799) box27686_0_gram707 box27686_0_gram708
private theorem box27686_0_gram706_checked : box27686_0_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram705_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram706_run box27686_0_gram706_left_eq box27686_0_gram706_right_eq box27686_0_gram707_checked box27686_0_gram708_checked

private def box27686_0_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram705_right.bind (run row27686Orientation.signs 7 0x42312130327032a7a37143717031))).map Grid.toRows)
private def box27686_0_gram709_run0 : Option (Grid 12) := box27686_0_gram709_run0Rows.map Grid.ofRows
private theorem box27686_0_gram709_run0_eq : (box27686_0_gram705_right.bind (run row27686Orientation.signs 7 0x42312130327032a7a37143717031)) = box27686_0_gram709_run0 := by decide +kernel

private theorem box27686_0_gram709_run : box27686_0_gram705_right.bind (run row27686Orientation.signs 7 0x42312130327032a7a37143717031) = box27686_0_gram709_run0 :=
  box27686_0_gram709_run0_eq

private def box27686_0_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram709_run0 0 0 1 7 (-49302888639799) false).map Grid.toRows)
private def box27686_0_gram709_left : Option (Grid 12) := box27686_0_gram709_leftRows.map Grid.ofRows
private theorem box27686_0_gram709_left_eq : splitChild? row27686Orientation.signs box27686_0_gram709_run0 0 0 1 7 (-49302888639799) false = box27686_0_gram709_left := by decide +kernel

private def box27686_0_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram709_run0 0 0 1 7 (-49302888639799) true).map Grid.toRows)
private def box27686_0_gram709_right : Option (Grid 12) := box27686_0_gram709_rightRows.map Grid.ofRows
private theorem box27686_0_gram709_right_eq : splitChild? row27686Orientation.signs box27686_0_gram709_run0 0 0 1 7 (-49302888639799) true = box27686_0_gram709_right := by decide +kernel

private def box27686_0_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram709_left.bind (run row27686Orientation.signs 32 0x817661a587a381939143a672a3727621a32198a0a9402130321043a721a761a580a3a073a472a372a072a27142714031a6212130321032a72174a371a2714271))).map Grid.toRows)
private def box27686_0_gram710_run0 : Option (Grid 12) := box27686_0_gram710_run0Rows.map Grid.ofRows
private theorem box27686_0_gram710_run0_eq : (box27686_0_gram709_left.bind (run row27686Orientation.signs 32 0x817661a587a381939143a672a3727621a32198a0a9402130321043a721a761a580a3a073a472a372a072a27142714031a6212130321032a72174a371a2714271)) = box27686_0_gram710_run0 := by decide +kernel

private theorem box27686_0_gram710_run : box27686_0_gram709_left.bind (run row27686Orientation.signs 32 0x817661a587a381939143a672a3727621a32198a0a9402130321043a721a761a580a3a073a472a372a072a27142714031a6212130321032a72174a371a2714271) = box27686_0_gram710_run0 :=
  box27686_0_gram710_run0_eq

def box27686_0_gram710 : Tree 12 := .close 32 0x817661a587a381939143a672a3727621a32198a0a9402130321043a721a761a580a3a073a472a372a072a27142714031a6212130321032a72174a371a2714271
private theorem box27686_0_gram710_checked : box27686_0_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram710_run (by decide +kernel)

private def box27686_0_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram709_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_0_gram711_run0 : Option (Grid 12) := box27686_0_gram711_run0Rows.map Grid.ofRows
private theorem box27686_0_gram711_run0_eq : (box27686_0_gram709_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_0_gram711_run0 := by decide +kernel

private theorem box27686_0_gram711_run : box27686_0_gram709_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_0_gram711_run0 :=
  box27686_0_gram711_run0_eq

def box27686_0_gram711 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_0_gram711_checked : box27686_0_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram709_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram711_run (by decide +kernel)

def box27686_0_gram709 : Tree 12 := .split 7 0x42312130327032a7a37143717031 1 7 (-49302888639799) box27686_0_gram710 box27686_0_gram711
private theorem box27686_0_gram709_checked : box27686_0_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram705_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram709_run box27686_0_gram709_left_eq box27686_0_gram709_right_eq box27686_0_gram710_checked box27686_0_gram711_checked

def box27686_0_gram705 : Tree 12 := .split 6 0x43a742a761a5a273a471a371 3 7 (94562037123801) box27686_0_gram706 box27686_0_gram709
private theorem box27686_0_gram705_checked : box27686_0_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram705_run box27686_0_gram705_left_eq box27686_0_gram705_right_eq box27686_0_gram706_checked box27686_0_gram709_checked

def box27686_0_gram697 : Tree 12 := .split 1 0x9541 1 10 (132586579960203) box27686_0_gram698 box27686_0_gram705
private theorem box27686_0_gram697_checked : box27686_0_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram696_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram697_run box27686_0_gram697_left_eq box27686_0_gram697_right_eq box27686_0_gram698_checked box27686_0_gram705_checked

private def box27686_0_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram696_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_0_gram712_run0 : Option (Grid 12) := box27686_0_gram712_run0Rows.map Grid.ofRows
private theorem box27686_0_gram712_run0_eq : (box27686_0_gram696_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_0_gram712_run0 := by decide +kernel

private theorem box27686_0_gram712_run : box27686_0_gram696_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_0_gram712_run0 :=
  box27686_0_gram712_run0_eq

private def box27686_0_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram712_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram712_left : Option (Grid 12) := box27686_0_gram712_leftRows.map Grid.ofRows
private theorem box27686_0_gram712_left_eq : splitChild? row27686Orientation.signs box27686_0_gram712_run0 0 0 1 10 (132586579960203) false = box27686_0_gram712_left := by decide +kernel

private def box27686_0_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram712_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram712_right : Option (Grid 12) := box27686_0_gram712_rightRows.map Grid.ofRows
private theorem box27686_0_gram712_right_eq : splitChild? row27686Orientation.signs box27686_0_gram712_run0 0 0 1 10 (132586579960203) true = box27686_0_gram712_right := by decide +kernel

private def box27686_0_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram712_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_0_gram713_run0 : Option (Grid 12) := box27686_0_gram713_run0Rows.map Grid.ofRows
private theorem box27686_0_gram713_run0_eq : (box27686_0_gram712_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_0_gram713_run0 := by decide +kernel

private theorem box27686_0_gram713_run : box27686_0_gram712_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_0_gram713_run0 :=
  box27686_0_gram713_run0_eq

private def box27686_0_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram713_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram713_left : Option (Grid 12) := box27686_0_gram713_leftRows.map Grid.ofRows
private theorem box27686_0_gram713_left_eq : splitChild? row27686Orientation.signs box27686_0_gram713_run0 0 0 3 7 (94562037123801) false = box27686_0_gram713_left := by decide +kernel

private def box27686_0_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram713_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram713_right : Option (Grid 12) := box27686_0_gram713_rightRows.map Grid.ofRows
private theorem box27686_0_gram713_right_eq : splitChild? row27686Orientation.signs box27686_0_gram713_run0 0 0 3 7 (94562037123801) true = box27686_0_gram713_right := by decide +kernel

private def box27686_0_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram713_left.bind (run row27686Orientation.signs 6 0x40319230213043a787a3a371))).map Grid.toRows)
private def box27686_0_gram714_run0 : Option (Grid 12) := box27686_0_gram714_run0Rows.map Grid.ofRows
private theorem box27686_0_gram714_run0_eq : (box27686_0_gram713_left.bind (run row27686Orientation.signs 6 0x40319230213043a787a3a371)) = box27686_0_gram714_run0 := by decide +kernel

private theorem box27686_0_gram714_run : box27686_0_gram713_left.bind (run row27686Orientation.signs 6 0x40319230213043a787a3a371) = box27686_0_gram714_run0 :=
  box27686_0_gram714_run0_eq

private def box27686_0_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram714_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram714_left : Option (Grid 12) := box27686_0_gram714_leftRows.map Grid.ofRows
private theorem box27686_0_gram714_left_eq : splitChild? row27686Orientation.signs box27686_0_gram714_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram714_left := by decide +kernel

private def box27686_0_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram714_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram714_right : Option (Grid 12) := box27686_0_gram714_rightRows.map Grid.ofRows
private theorem box27686_0_gram714_right_eq : splitChild? row27686Orientation.signs box27686_0_gram714_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram714_right := by decide +kernel

private def box27686_0_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram714_left.bind (run row27686Orientation.signs 25 0x21738193a0729541984054715371403184a08490327098408473a273a07380739143a07287a175a1a4718471a37143717031))).map Grid.toRows)
private def box27686_0_gram715_run0 : Option (Grid 12) := box27686_0_gram715_run0Rows.map Grid.ofRows
private theorem box27686_0_gram715_run0_eq : (box27686_0_gram714_left.bind (run row27686Orientation.signs 25 0x21738193a0729541984054715371403184a08490327098408473a273a07380739143a07287a175a1a4718471a37143717031)) = box27686_0_gram715_run0 := by decide +kernel

private theorem box27686_0_gram715_run : box27686_0_gram714_left.bind (run row27686Orientation.signs 25 0x21738193a0729541984054715371403184a08490327098408473a273a07380739143a07287a175a1a4718471a37143717031) = box27686_0_gram715_run0 :=
  box27686_0_gram715_run0_eq

private def box27686_0_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram715_run0 0 0 1 10 (120688909771574) false).map Grid.toRows)
private def box27686_0_gram715_left : Option (Grid 12) := box27686_0_gram715_leftRows.map Grid.ofRows
private theorem box27686_0_gram715_left_eq : splitChild? row27686Orientation.signs box27686_0_gram715_run0 0 0 1 10 (120688909771574) false = box27686_0_gram715_left := by decide +kernel

private def box27686_0_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram715_run0 0 0 1 10 (120688909771574) true).map Grid.toRows)
private def box27686_0_gram715_right : Option (Grid 12) := box27686_0_gram715_rightRows.map Grid.ofRows
private theorem box27686_0_gram715_right_eq : splitChild? row27686Orientation.signs box27686_0_gram715_run0 0 0 1 10 (120688909771574) true = box27686_0_gram715_right := by decide +kernel

private def box27686_0_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram715_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b886a561a58073a6539672635287a1857192a032a0a940984063208193a2735273a07397539143a072607284715371705184a032a08490984043a79174a9839783a2738073507387a175a1a471a371))).map Grid.toRows)
private def box27686_0_gram716_run0 : Option (Grid 12) := box27686_0_gram716_run0Rows.map Grid.ofRows
private theorem box27686_0_gram716_run0_eq : (box27686_0_gram715_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b886a561a58073a6539672635287a1857192a032a0a940984063208193a2735273a07397539143a072607284715371705184a032a08490984043a79174a9839783a2738073507387a175a1a471a371)) = box27686_0_gram716_run0 := by decide +kernel

private def box27686_0_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram716_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b886a561a58073a6539672635287a1))).map Grid.toRows)
private def box27686_0_gram716_run32 : Option (Grid 12) := box27686_0_gram716_run32Rows.map Grid.ofRows
private theorem box27686_0_gram716_run32_eq : (box27686_0_gram716_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b886a561a58073a6539672635287a1)) = box27686_0_gram716_run32 := by decide +kernel

private theorem box27686_0_gram716_run : box27686_0_gram715_left.bind (run row27686Orientation.signs 44 0x70627681608186b996b886a561a58073a6539672635287a1857192a032a0a940984063208193a2735273a07397539143a072607284715371705184a032a08490984043a79174a9839783a2738073507387a175a1a471a371) = box27686_0_gram716_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x70627681608186b996b886a561a58073a6539672635287a1857192a032a0a940984063208193a2735273a07397539143a072607284715371705184a032a08490984043a79174a9839783a2738073507387a175a1a471a371 box27686_0_gram716_run0_eq (box27686_0_gram716_run32_eq)

def box27686_0_gram716 : Tree 12 := .close 44 0x70627681608186b996b886a561a58073a6539672635287a1857192a032a0a940984063208193a2735273a07397539143a072607284715371705184a032a08490984043a79174a9839783a2738073507387a175a1a471a371
private theorem box27686_0_gram716_checked : box27686_0_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram715_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram716_run (by decide +kernel)

private def box27686_0_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram715_right.bind (run row27686Orientation.signs 32 0x81628132827182612130321086b996b821a761a598a387a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a175a1a471a371))).map Grid.toRows)
private def box27686_0_gram717_run0 : Option (Grid 12) := box27686_0_gram717_run0Rows.map Grid.ofRows
private theorem box27686_0_gram717_run0_eq : (box27686_0_gram715_right.bind (run row27686Orientation.signs 32 0x81628132827182612130321086b996b821a761a598a387a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a175a1a471a371)) = box27686_0_gram717_run0 := by decide +kernel

private def box27686_0_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram717_run0.bind (run row27686Orientation.signs 7 0x81628132827182612130321086b9))).map Grid.toRows)
private def box27686_0_gram717_run32 : Option (Grid 12) := box27686_0_gram717_run32Rows.map Grid.ofRows
private theorem box27686_0_gram717_run32_eq : (box27686_0_gram717_run0.bind (run row27686Orientation.signs 7 0x81628132827182612130321086b9)) = box27686_0_gram717_run32 := by decide +kernel

private theorem box27686_0_gram717_run : box27686_0_gram715_right.bind (run row27686Orientation.signs 39 0x81628132827182612130321086b996b821a761a598a387a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a175a1a471a371) = box27686_0_gram717_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81628132827182612130321086b996b821a761a598a387a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a175a1a471a371 box27686_0_gram717_run0_eq (box27686_0_gram717_run32_eq)

def box27686_0_gram717 : Tree 12 := .close 39 0x81628132827182612130321086b996b821a761a598a387a3a9839672a372a271a621862192a082a032a0a94098402130321082a732a721a761a5a9839783a273a0738073975387a175a1a471a371
private theorem box27686_0_gram717_checked : box27686_0_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram715_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram717_run (by decide +kernel)

def box27686_0_gram715 : Tree 12 := .split 25 0x21738193a0729541984054715371403184a08490327098408473a273a07380739143a07287a175a1a4718471a37143717031 1 10 (120688909771574) box27686_0_gram716 box27686_0_gram717
private theorem box27686_0_gram715_checked : box27686_0_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram715_run box27686_0_gram715_left_eq box27686_0_gram715_right_eq box27686_0_gram716_checked box27686_0_gram717_checked

private def box27686_0_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram714_right.bind (run row27686Orientation.signs 32 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173a37287a176212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a37260722130321021a7a273537121303210217375a1a3717031))).map Grid.toRows)
private def box27686_0_gram718_run0 : Option (Grid 12) := box27686_0_gram718_run0Rows.map Grid.ofRows
private theorem box27686_0_gram718_run0_eq : (box27686_0_gram714_right.bind (run row27686Orientation.signs 32 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173a37287a176212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a37260722130321021a7a273537121303210217375a1a3717031)) = box27686_0_gram718_run0 := by decide +kernel

private def box27686_0_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram718_run0.bind (run row27686Orientation.signs 23 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173))).map Grid.toRows)
private def box27686_0_gram718_run32 : Option (Grid 12) := box27686_0_gram718_run32Rows.map Grid.ofRows
private theorem box27686_0_gram718_run32_eq : (box27686_0_gram718_run0.bind (run row27686Orientation.signs 23 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173)) = box27686_0_gram718_run32 := by decide +kernel

private theorem box27686_0_gram718_run : box27686_0_gram714_right.bind (run row27686Orientation.signs 55 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173a37287a176212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a37260722130321021a7a273537121303210217375a1a3717031) = box27686_0_gram718_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173a37287a176212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a37260722130321021a7a273537121303210217375a1a3717031 box27686_0_gram718_run0_eq (box27686_0_gram718_run32_eq)

def box27686_0_gram718 : Tree 12 := .close 55 0x21868176617587a375a382a3a2738173a382a372867187618261862176212130321021a7617587a3a27382738173a37287a176212130321021a761a587a3a273a6537653a372635221306320321021a7a2735273a37260722130321021a7a273537121303210217375a1a3717031
private theorem box27686_0_gram718_checked : box27686_0_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram714_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram718_run (by decide +kernel)

def box27686_0_gram714 : Tree 12 := .split 6 0x40319230213043a787a3a371 1 7 (-25507548262540) box27686_0_gram715 box27686_0_gram718
private theorem box27686_0_gram714_checked : box27686_0_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram713_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram714_run box27686_0_gram714_left_eq box27686_0_gram714_right_eq box27686_0_gram715_checked box27686_0_gram718_checked

private def box27686_0_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram713_right.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_0_gram719_run0 : Option (Grid 12) := box27686_0_gram719_run0Rows.map Grid.ofRows
private theorem box27686_0_gram719_run0_eq : (box27686_0_gram713_right.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_0_gram719_run0 := by decide +kernel

private theorem box27686_0_gram719_run : box27686_0_gram713_right.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_0_gram719_run0 :=
  box27686_0_gram719_run0_eq

private def box27686_0_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram719_run0 0 0 1 7 (-25507548262540) false).map Grid.toRows)
private def box27686_0_gram719_left : Option (Grid 12) := box27686_0_gram719_leftRows.map Grid.ofRows
private theorem box27686_0_gram719_left_eq : splitChild? row27686Orientation.signs box27686_0_gram719_run0 0 0 1 7 (-25507548262540) false = box27686_0_gram719_left := by decide +kernel

private def box27686_0_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram719_run0 0 0 1 7 (-25507548262540) true).map Grid.toRows)
private def box27686_0_gram719_right : Option (Grid 12) := box27686_0_gram719_rightRows.map Grid.ofRows
private theorem box27686_0_gram719_right_eq : splitChild? row27686Orientation.signs box27686_0_gram719_run0 0 0 1 7 (-25507548262540) true = box27686_0_gram719_right := by decide +kernel

private def box27686_0_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram719_left.bind (run row27686Orientation.signs 30 0x8176617587a3a372a2717621a3212130321021a761a5a271a62121306120321021a7a2712130321021a7a271213032a721a7a273607275a1a3717031))).map Grid.toRows)
private def box27686_0_gram720_run0 : Option (Grid 12) := box27686_0_gram720_run0Rows.map Grid.ofRows
private theorem box27686_0_gram720_run0_eq : (box27686_0_gram719_left.bind (run row27686Orientation.signs 30 0x8176617587a3a372a2717621a3212130321021a761a5a271a62121306120321021a7a2712130321021a7a271213032a721a7a273607275a1a3717031)) = box27686_0_gram720_run0 := by decide +kernel

private theorem box27686_0_gram720_run : box27686_0_gram719_left.bind (run row27686Orientation.signs 30 0x8176617587a3a372a2717621a3212130321021a761a5a271a62121306120321021a7a2712130321021a7a271213032a721a7a273607275a1a3717031) = box27686_0_gram720_run0 :=
  box27686_0_gram720_run0_eq

def box27686_0_gram720 : Tree 12 := .close 30 0x8176617587a3a372a2717621a3212130321021a761a5a271a62121306120321021a7a2712130321021a7a271213032a721a7a273607275a1a3717031
private theorem box27686_0_gram720_checked : box27686_0_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram720_run (by decide +kernel)

private def box27686_0_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram719_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_0_gram721_run0 : Option (Grid 12) := box27686_0_gram721_run0Rows.map Grid.ofRows
private theorem box27686_0_gram721_run0_eq : (box27686_0_gram719_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a273a371)) = box27686_0_gram721_run0 := by decide +kernel

private theorem box27686_0_gram721_run : box27686_0_gram719_right.bind (run row27686Orientation.signs 12 0x321021a7a273a372a27132712130321032a721a7a273a371) = box27686_0_gram721_run0 :=
  box27686_0_gram721_run0_eq

def box27686_0_gram721 : Tree 12 := .close 12 0x321021a7a273a372a27132712130321032a721a7a273a371
private theorem box27686_0_gram721_checked : box27686_0_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram719_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram721_run (by decide +kernel)

def box27686_0_gram719 : Tree 12 := .split 5 0x2130327032a7a3717031 1 7 (-25507548262540) box27686_0_gram720 box27686_0_gram721
private theorem box27686_0_gram719_checked : box27686_0_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram713_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram719_run box27686_0_gram719_left_eq box27686_0_gram719_right_eq box27686_0_gram720_checked box27686_0_gram721_checked

def box27686_0_gram713 : Tree 12 := .split 1 0xa471 3 7 (94562037123801) box27686_0_gram714 box27686_0_gram719
private theorem box27686_0_gram713_checked : box27686_0_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram712_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram713_run box27686_0_gram713_left_eq box27686_0_gram713_right_eq box27686_0_gram714_checked box27686_0_gram719_checked

private def box27686_0_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram712_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371))).map Grid.toRows)
private def box27686_0_gram722_run0 : Option (Grid 12) := box27686_0_gram722_run0Rows.map Grid.ofRows
private theorem box27686_0_gram722_run0_eq : (box27686_0_gram712_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371)) = box27686_0_gram722_run0 := by decide +kernel

private theorem box27686_0_gram722_run : box27686_0_gram712_right.bind (run row27686Orientation.signs 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371) = box27686_0_gram722_run0 :=
  box27686_0_gram722_run0_eq

def box27686_0_gram722 : Tree 12 := .close 20 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a271213032a721a7a273a371
private theorem box27686_0_gram722_checked : box27686_0_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram712_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram722_run (by decide +kernel)

def box27686_0_gram712 : Tree 12 := .split 2 0x32707031 1 10 (132586579960203) box27686_0_gram713 box27686_0_gram722
private theorem box27686_0_gram712_checked : box27686_0_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram696_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram712_run box27686_0_gram712_left_eq box27686_0_gram712_right_eq box27686_0_gram713_checked box27686_0_gram722_checked

def box27686_0_gram696 : Tree 12 := .split 0 0x0 1 7 (-37405218451169) box27686_0_gram697 box27686_0_gram712
theorem box27686_0_gram696_checked : box27686_0_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram670_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram696_run box27686_0_gram696_left_eq box27686_0_gram696_right_eq box27686_0_gram697_checked box27686_0_gram712_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
