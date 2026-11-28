module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box13.Bounds

/-! # Gram checks for row 27928 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_13_gram64_run : box27928_13_gram0_right.bind (run row27928Orientation.signs 0 0x0) = box27928_13_gram0_right :=
  run_from_zero row27928Orientation.signs 0 box27928_13_gram0_right

private def box27928_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram0_right 0 0 1 6 (75363831826668) false).map Grid.toRows)
private def box27928_13_gram64_left : Option (Grid 12) := box27928_13_gram64_leftRows.map Grid.ofRows
private theorem box27928_13_gram64_left_eq : splitChild? row27928Orientation.signs box27928_13_gram0_right 0 0 1 6 (75363831826668) false = box27928_13_gram64_left := by decide +kernel

private def box27928_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram0_right 0 0 1 6 (75363831826668) true).map Grid.toRows)
private def box27928_13_gram64_right : Option (Grid 12) := box27928_13_gram64_rightRows.map Grid.ofRows
private theorem box27928_13_gram64_right_eq : splitChild? row27928Orientation.signs box27928_13_gram0_right 0 0 1 6 (75363831826668) true = box27928_13_gram64_right := by decide +kernel

private def box27928_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram64_left.bind (run row27928Orientation.signs 1 0x6031))).map Grid.toRows)
private def box27928_13_gram65_run0 : Option (Grid 12) := box27928_13_gram65_run0Rows.map Grid.ofRows
private theorem box27928_13_gram65_run0_eq : (box27928_13_gram64_left.bind (run row27928Orientation.signs 1 0x6031)) = box27928_13_gram65_run0 := by decide +kernel

private theorem box27928_13_gram65_run : box27928_13_gram64_left.bind (run row27928Orientation.signs 1 0x6031) = box27928_13_gram65_run0 :=
  box27928_13_gram65_run0_eq

private def box27928_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram65_run0 0 0 1 9 (157871142722343) false).map Grid.toRows)
private def box27928_13_gram65_left : Option (Grid 12) := box27928_13_gram65_leftRows.map Grid.ofRows
private theorem box27928_13_gram65_left_eq : splitChild? row27928Orientation.signs box27928_13_gram65_run0 0 0 1 9 (157871142722343) false = box27928_13_gram65_left := by decide +kernel

private def box27928_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram65_run0 0 0 1 9 (157871142722343) true).map Grid.toRows)
private def box27928_13_gram65_right : Option (Grid 12) := box27928_13_gram65_rightRows.map Grid.ofRows
private theorem box27928_13_gram65_right_eq : splitChild? row27928Orientation.signs box27928_13_gram65_run0 0 0 1 9 (157871142722343) true = box27928_13_gram65_right := by decide +kernel

private def box27928_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram65_left.bind (run row27928Orientation.signs 2 0x21909031))).map Grid.toRows)
private def box27928_13_gram66_run0 : Option (Grid 12) := box27928_13_gram66_run0Rows.map Grid.ofRows
private theorem box27928_13_gram66_run0_eq : (box27928_13_gram65_left.bind (run row27928Orientation.signs 2 0x21909031)) = box27928_13_gram66_run0 := by decide +kernel

private theorem box27928_13_gram66_run : box27928_13_gram65_left.bind (run row27928Orientation.signs 2 0x21909031) = box27928_13_gram66_run0 :=
  box27928_13_gram66_run0_eq

private def box27928_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram66_run0 0 0 1 6 (51523061964498) false).map Grid.toRows)
private def box27928_13_gram66_left : Option (Grid 12) := box27928_13_gram66_leftRows.map Grid.ofRows
private theorem box27928_13_gram66_left_eq : splitChild? row27928Orientation.signs box27928_13_gram66_run0 0 0 1 6 (51523061964498) false = box27928_13_gram66_left := by decide +kernel

private def box27928_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram66_run0 0 0 1 6 (51523061964498) true).map Grid.toRows)
private def box27928_13_gram66_right : Option (Grid 12) := box27928_13_gram66_rightRows.map Grid.ofRows
private theorem box27928_13_gram66_right_eq : splitChild? row27928Orientation.signs box27928_13_gram66_run0 0 0 1 6 (51523061964498) true = box27928_13_gram66_right := by decide +kernel

private def box27928_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram66_left.bind (run row27928Orientation.signs 3 0x946154616031))).map Grid.toRows)
private def box27928_13_gram67_run0 : Option (Grid 12) := box27928_13_gram67_run0Rows.map Grid.ofRows
private theorem box27928_13_gram67_run0_eq : (box27928_13_gram66_left.bind (run row27928Orientation.signs 3 0x946154616031)) = box27928_13_gram67_run0 := by decide +kernel

private theorem box27928_13_gram67_run : box27928_13_gram66_left.bind (run row27928Orientation.signs 3 0x946154616031) = box27928_13_gram67_run0 :=
  box27928_13_gram67_run0_eq

private def box27928_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram67_run0 0 0 1 9 (136839912625630) false).map Grid.toRows)
private def box27928_13_gram67_left : Option (Grid 12) := box27928_13_gram67_leftRows.map Grid.ofRows
private theorem box27928_13_gram67_left_eq : splitChild? row27928Orientation.signs box27928_13_gram67_run0 0 0 1 9 (136839912625630) false = box27928_13_gram67_left := by decide +kernel

private def box27928_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram67_run0 0 0 1 9 (136839912625630) true).map Grid.toRows)
private def box27928_13_gram67_right : Option (Grid 12) := box27928_13_gram67_rightRows.map Grid.ofRows
private theorem box27928_13_gram67_right_eq : splitChild? row27928Orientation.signs box27928_13_gram67_run0 0 0 1 9 (136839912625630) true = box27928_13_gram67_right := by decide +kernel

private def box27928_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram67_left.bind (run row27928Orientation.signs 32 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092a0624391329192615061602194a021303210a2966092a062329192615261602121303210a29632919261213032108691a2913291219081939261823190312190))).map Grid.toRows)
private def box27928_13_gram68_run0 : Option (Grid 12) := box27928_13_gram68_run0Rows.map Grid.ofRows
private theorem box27928_13_gram68_run0_eq : (box27928_13_gram67_left.bind (run row27928Orientation.signs 32 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092a0624391329192615061602194a021303210a2966092a062329192615261602121303210a29632919261213032108691a2913291219081939261823190312190)) = box27928_13_gram68_run0 := by decide +kernel

private def box27928_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram68_run0.bind (run row27928Orientation.signs 32 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092))).map Grid.toRows)
private def box27928_13_gram68_run32 : Option (Grid 12) := box27928_13_gram68_run32Rows.map Grid.ofRows
private theorem box27928_13_gram68_run32_eq : (box27928_13_gram68_run0.bind (run row27928Orientation.signs 32 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092)) = box27928_13_gram68_run32 := by decide +kernel

private def box27928_13_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram68_run32.bind (run row27928Orientation.signs 32 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296))).map Grid.toRows)
private def box27928_13_gram68_run64 : Option (Grid 12) := box27928_13_gram68_run64Rows.map Grid.ofRows
private theorem box27928_13_gram68_run64_eq : (box27928_13_gram68_run32.bind (run row27928Orientation.signs 32 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296)) = box27928_13_gram68_run64 := by decide +kernel

private def box27928_13_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram68_run64.bind (run row27928Orientation.signs 9 0xa06232914051543160212130321060a9a296))).map Grid.toRows)
private def box27928_13_gram68_run96 : Option (Grid 12) := box27928_13_gram68_run96Rows.map Grid.ofRows
private theorem box27928_13_gram68_run96_eq : (box27928_13_gram68_run64.bind (run row27928Orientation.signs 9 0xa06232914051543160212130321060a9a296)) = box27928_13_gram68_run96 := by decide +kernel

private theorem box27928_13_gram68_run : box27928_13_gram67_left.bind (run row27928Orientation.signs 105 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092a0624391329192615061602194a021303210a2966092a062329192615261602121303210a29632919261213032108691a2913291219081939261823190312190) = box27928_13_gram68_run96 :=
  run_from_eq row27928Orientation.signs 32 73 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092a0624391329192615061602194a021303210a2966092a062329192615261602121303210a29632919261213032108691a2913291219081939261823190312190 box27928_13_gram68_run0_eq (run_from_eq row27928Orientation.signs 32 41 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092 box27928_13_gram68_run32_eq (run_from_eq row27928Orientation.signs 32 9 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296 box27928_13_gram68_run64_eq (box27928_13_gram68_run96_eq)))

private def box27928_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram68_run96 0 0 1 6 (39602677033413) false).map Grid.toRows)
private def box27928_13_gram68_left : Option (Grid 12) := box27928_13_gram68_leftRows.map Grid.ofRows
private theorem box27928_13_gram68_left_eq : splitChild? row27928Orientation.signs box27928_13_gram68_run96 0 0 1 6 (39602677033413) false = box27928_13_gram68_left := by decide +kernel

private def box27928_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_13_gram68_run96 0 0 1 6 (39602677033413) true).map Grid.toRows)
private def box27928_13_gram68_right : Option (Grid 12) := box27928_13_gram68_rightRows.map Grid.ofRows
private theorem box27928_13_gram68_right_eq : splitChild? row27928Orientation.signs box27928_13_gram68_run96 0 0 1 6 (39602677033413) true = box27928_13_gram68_right := by decide +kernel

private def box27928_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram68_left.bind (run row27928Orientation.signs 6 0x208686936391829182616351))).map Grid.toRows)
private def box27928_13_gram69_run0 : Option (Grid 12) := box27928_13_gram69_run0Rows.map Grid.ofRows
private theorem box27928_13_gram69_run0_eq : (box27928_13_gram68_left.bind (run row27928Orientation.signs 6 0x208686936391829182616351)) = box27928_13_gram69_run0 := by decide +kernel

private theorem box27928_13_gram69_run : box27928_13_gram68_left.bind (run row27928Orientation.signs 6 0x208686936391829182616351) = box27928_13_gram69_run0 :=
  box27928_13_gram69_run0_eq

def box27928_13_gram69 : Tree 12 := .close 6 0x208686936391829182616351
private theorem box27928_13_gram69_checked : box27928_13_gram69.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box27928_13_gram69_run (by decide +kernel)

private def box27928_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram68_right.bind (run row27928Orientation.signs 32 0x64214287849382932193439142913291872194a032107164715482938193219376a2a762a06275329132329192618261405154312130321064a9a296219660928691439132919461546143619261603194a021303210))).map Grid.toRows)
private def box27928_13_gram70_run0 : Option (Grid 12) := box27928_13_gram70_run0Rows.map Grid.ofRows
private theorem box27928_13_gram70_run0_eq : (box27928_13_gram68_right.bind (run row27928Orientation.signs 32 0x64214287849382932193439142913291872194a032107164715482938193219376a2a762a06275329132329192618261405154312130321064a9a296219660928691439132919461546143619261603194a021303210)) = box27928_13_gram70_run0 := by decide +kernel

private def box27928_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram70_run0.bind (run row27928Orientation.signs 11 0x64214287849382932193439142913291872194a03210))).map Grid.toRows)
private def box27928_13_gram70_run32 : Option (Grid 12) := box27928_13_gram70_run32Rows.map Grid.ofRows
private theorem box27928_13_gram70_run32_eq : (box27928_13_gram70_run0.bind (run row27928Orientation.signs 11 0x64214287849382932193439142913291872194a03210)) = box27928_13_gram70_run32 := by decide +kernel

private theorem box27928_13_gram70_run : box27928_13_gram68_right.bind (run row27928Orientation.signs 43 0x64214287849382932193439142913291872194a032107164715482938193219376a2a762a06275329132329192618261405154312130321064a9a296219660928691439132919461546143619261603194a021303210) = box27928_13_gram70_run32 :=
  run_from_eq row27928Orientation.signs 32 11 0x64214287849382932193439142913291872194a032107164715482938193219376a2a762a06275329132329192618261405154312130321064a9a296219660928691439132919461546143619261603194a021303210 box27928_13_gram70_run0_eq (box27928_13_gram70_run32_eq)

def box27928_13_gram70 : Tree 12 := .close 43 0x64214287849382932193439142913291872194a032107164715482938193219376a2a762a06275329132329192618261405154312130321064a9a296219660928691439132919461546143619261603194a021303210
private theorem box27928_13_gram70_checked : box27928_13_gram70.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram70_run (by decide +kernel)

def box27928_13_gram68 : Tree 12 := .split 105 0xa06232914051543160212130321060a9a29643913291926194a021303210a06232914051543160212130321060a9a0955092a0624391329121309520321060a995415431602194a0529021303210a2965296a0955092a062439132919261405195415431602194a05290213095203210a29652966092a0624391329192615061405195415431602194a021303210a2966092a0624391329192615061602194a021303210a2966092a062329192615261602121303210a29632919261213032108691a2913291219081939261823190312190 1 6 (39602677033413) box27928_13_gram69 box27928_13_gram70
private theorem box27928_13_gram68_checked : box27928_13_gram68.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram68_run box27928_13_gram68_left_eq box27928_13_gram68_right_eq box27928_13_gram69_checked box27928_13_gram70_checked

private def box27928_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram67_right.bind (run row27928Orientation.signs 4 0x3120219632912190))).map Grid.toRows)
private def box27928_13_gram71_run0 : Option (Grid 12) := box27928_13_gram71_run0Rows.map Grid.ofRows
private theorem box27928_13_gram71_run0_eq : (box27928_13_gram67_right.bind (run row27928Orientation.signs 4 0x3120219632912190)) = box27928_13_gram71_run0 := by decide +kernel

private theorem box27928_13_gram71_run : box27928_13_gram67_right.bind (run row27928Orientation.signs 4 0x3120219632912190) = box27928_13_gram71_run0 :=
  box27928_13_gram71_run0_eq

def box27928_13_gram71 : Tree 12 := .close 4 0x3120219632912190
private theorem box27928_13_gram71_checked : box27928_13_gram71.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram71_run (by decide +kernel)

def box27928_13_gram67 : Tree 12 := .split 3 0x946154616031 1 9 (136839912625630) box27928_13_gram68 box27928_13_gram71
private theorem box27928_13_gram67_checked : box27928_13_gram67.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram67_run box27928_13_gram67_left_eq box27928_13_gram67_right_eq box27928_13_gram68_checked box27928_13_gram71_checked

private def box27928_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram66_right.bind (run row27928Orientation.signs 4 0x9120921021969162))).map Grid.toRows)
private def box27928_13_gram72_run0 : Option (Grid 12) := box27928_13_gram72_run0Rows.map Grid.ofRows
private theorem box27928_13_gram72_run0_eq : (box27928_13_gram66_right.bind (run row27928Orientation.signs 4 0x9120921021969162)) = box27928_13_gram72_run0 := by decide +kernel

private theorem box27928_13_gram72_run : box27928_13_gram66_right.bind (run row27928Orientation.signs 4 0x9120921021969162) = box27928_13_gram72_run0 :=
  box27928_13_gram72_run0_eq

def box27928_13_gram72 : Tree 12 := .close 4 0x9120921021969162
private theorem box27928_13_gram72_checked : box27928_13_gram72.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram72_run (by decide +kernel)

def box27928_13_gram66 : Tree 12 := .split 2 0x21909031 1 6 (51523061964498) box27928_13_gram67 box27928_13_gram72
private theorem box27928_13_gram66_checked : box27928_13_gram66.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram66_run box27928_13_gram66_left_eq box27928_13_gram66_right_eq box27928_13_gram67_checked box27928_13_gram72_checked

private def box27928_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram65_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193))).map Grid.toRows)
private def box27928_13_gram73_run0 : Option (Grid 12) := box27928_13_gram73_run0Rows.map Grid.ofRows
private theorem box27928_13_gram73_run0_eq : (box27928_13_gram65_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193)) = box27928_13_gram73_run0 := by decide +kernel

private theorem box27928_13_gram73_run : box27928_13_gram65_right.bind (run row27928Orientation.signs 8 0x6031602121306120321061a92196a193) = box27928_13_gram73_run0 :=
  box27928_13_gram73_run0_eq

def box27928_13_gram73 : Tree 12 := .close 8 0x6031602121306120321061a92196a193
private theorem box27928_13_gram73_checked : box27928_13_gram73.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram73_run (by decide +kernel)

def box27928_13_gram65 : Tree 12 := .split 1 0x6031 1 9 (157871142722343) box27928_13_gram66 box27928_13_gram73
private theorem box27928_13_gram65_checked : box27928_13_gram65.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box27928_13_gram65_run box27928_13_gram65_left_eq box27928_13_gram65_right_eq box27928_13_gram66_checked box27928_13_gram73_checked

private def box27928_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_13_gram64_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_13_gram74_run0 : Option (Grid 12) := box27928_13_gram74_run0Rows.map Grid.ofRows
private theorem box27928_13_gram74_run0_eq : (box27928_13_gram64_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_13_gram74_run0 := by decide +kernel

private theorem box27928_13_gram74_run : box27928_13_gram64_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_13_gram74_run0 :=
  box27928_13_gram74_run0_eq

def box27928_13_gram74 : Tree 12 := .close 2 0x31202196
private theorem box27928_13_gram74_checked : box27928_13_gram74.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box27928_13_gram74_run (by decide +kernel)

def box27928_13_gram64 : Tree 12 := .split 0 0x0 1 6 (75363831826668) box27928_13_gram65 box27928_13_gram74
theorem box27928_13_gram64_checked : box27928_13_gram64.checkToFrom row27928Orientation.signs (fun _ => false) box27928_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_13_gram64_run box27928_13_gram64_left_eq box27928_13_gram64_right_eq box27928_13_gram65_checked box27928_13_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
