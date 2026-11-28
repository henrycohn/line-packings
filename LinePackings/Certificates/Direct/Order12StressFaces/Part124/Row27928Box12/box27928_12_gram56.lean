module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

/-! # Gram checks for row 27928 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram0_right.bind (run row27928Orientation.signs 2 0x52969531))).map Grid.toRows)
private def box27928_12_gram56_run0 : Option (Grid 12) := box27928_12_gram56_run0Rows.map Grid.ofRows
private theorem box27928_12_gram56_run0_eq : (box27928_12_gram0_right.bind (run row27928Orientation.signs 2 0x52969531)) = box27928_12_gram56_run0 := by decide +kernel

private theorem box27928_12_gram56_run : box27928_12_gram0_right.bind (run row27928Orientation.signs 2 0x52969531) = box27928_12_gram56_run0 :=
  box27928_12_gram56_run0_eq

private def box27928_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram56_run0 0 0 1 6 (75402259697823) false).map Grid.toRows)
private def box27928_12_gram56_left : Option (Grid 12) := box27928_12_gram56_leftRows.map Grid.ofRows
private theorem box27928_12_gram56_left_eq : splitChild? row27928Orientation.signs box27928_12_gram56_run0 0 0 1 6 (75402259697823) false = box27928_12_gram56_left := by decide +kernel

private def box27928_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram56_run0 0 0 1 6 (75402259697823) true).map Grid.toRows)
private def box27928_12_gram56_right : Option (Grid 12) := box27928_12_gram56_rightRows.map Grid.ofRows
private theorem box27928_12_gram56_right_eq : splitChild? row27928Orientation.signs box27928_12_gram56_run0 0 0 1 6 (75402259697823) true = box27928_12_gram56_right := by decide +kernel

private theorem box27928_12_gram57_run : box27928_12_gram56_left.bind (run row27928Orientation.signs 0 0x0) = box27928_12_gram56_left :=
  run_from_zero row27928Orientation.signs 0 box27928_12_gram56_left

private def box27928_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram56_left 0 0 1 9 (158300510121777) false).map Grid.toRows)
private def box27928_12_gram57_left : Option (Grid 12) := box27928_12_gram57_leftRows.map Grid.ofRows
private theorem box27928_12_gram57_left_eq : splitChild? row27928Orientation.signs box27928_12_gram56_left 0 0 1 9 (158300510121777) false = box27928_12_gram57_left := by decide +kernel

private def box27928_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram56_left 0 0 1 9 (158300510121777) true).map Grid.toRows)
private def box27928_12_gram57_right : Option (Grid 12) := box27928_12_gram57_rightRows.map Grid.ofRows
private theorem box27928_12_gram57_right_eq : splitChild? row27928Orientation.signs box27928_12_gram56_left 0 0 1 9 (158300510121777) true = box27928_12_gram57_right := by decide +kernel

private def box27928_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram57_left.bind (run row27928Orientation.signs 2 0x21909031))).map Grid.toRows)
private def box27928_12_gram58_run0 : Option (Grid 12) := box27928_12_gram58_run0Rows.map Grid.ofRows
private theorem box27928_12_gram58_run0_eq : (box27928_12_gram57_left.bind (run row27928Orientation.signs 2 0x21909031)) = box27928_12_gram58_run0 := by decide +kernel

private theorem box27928_12_gram58_run : box27928_12_gram57_left.bind (run row27928Orientation.signs 2 0x21909031) = box27928_12_gram58_run0 :=
  box27928_12_gram58_run0_eq

private def box27928_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram58_run0 0 0 1 6 (50995210591140) false).map Grid.toRows)
private def box27928_12_gram58_left : Option (Grid 12) := box27928_12_gram58_leftRows.map Grid.ofRows
private theorem box27928_12_gram58_left_eq : splitChild? row27928Orientation.signs box27928_12_gram58_run0 0 0 1 6 (50995210591140) false = box27928_12_gram58_left := by decide +kernel

private def box27928_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram58_run0 0 0 1 6 (50995210591140) true).map Grid.toRows)
private def box27928_12_gram58_right : Option (Grid 12) := box27928_12_gram58_rightRows.map Grid.ofRows
private theorem box27928_12_gram58_right_eq : splitChild? row27928Orientation.signs box27928_12_gram58_run0 0 0 1 6 (50995210591140) true = box27928_12_gram58_right := by decide +kernel

private def box27928_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram58_left.bind (run row27928Orientation.signs 2 0x54616031))).map Grid.toRows)
private def box27928_12_gram59_run0 : Option (Grid 12) := box27928_12_gram59_run0Rows.map Grid.ofRows
private theorem box27928_12_gram59_run0_eq : (box27928_12_gram58_left.bind (run row27928Orientation.signs 2 0x54616031)) = box27928_12_gram59_run0 := by decide +kernel

private theorem box27928_12_gram59_run : box27928_12_gram58_left.bind (run row27928Orientation.signs 2 0x54616031) = box27928_12_gram59_run0 :=
  box27928_12_gram59_run0_eq

private def box27928_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram59_run0 0 0 1 9 (137025861352442) false).map Grid.toRows)
private def box27928_12_gram59_left : Option (Grid 12) := box27928_12_gram59_leftRows.map Grid.ofRows
private theorem box27928_12_gram59_left_eq : splitChild? row27928Orientation.signs box27928_12_gram59_run0 0 0 1 9 (137025861352442) false = box27928_12_gram59_left := by decide +kernel

private def box27928_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram59_run0 0 0 1 9 (137025861352442) true).map Grid.toRows)
private def box27928_12_gram59_right : Option (Grid 12) := box27928_12_gram59_rightRows.map Grid.ofRows
private theorem box27928_12_gram59_right_eq : splitChild? row27928Orientation.signs box27928_12_gram59_run0 0 0 1 9 (137025861352442) true = box27928_12_gram59_right := by decide +kernel

private def box27928_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram59_left.bind (run row27928Orientation.signs 32 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210a2966092a06243913291926152615061602194a021303210a2966092a0623291926121303210a2968691a2913291809192616021219081939261823190312190))).map Grid.toRows)
private def box27928_12_gram60_run0 : Option (Grid 12) := box27928_12_gram60_run0Rows.map Grid.ofRows
private theorem box27928_12_gram60_run0_eq : (box27928_12_gram59_left.bind (run row27928Orientation.signs 32 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210a2966092a06243913291926152615061602194a021303210a2966092a0623291926121303210a2968691a2913291809192616021219081939261823190312190)) = box27928_12_gram60_run0 := by decide +kernel

private def box27928_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram60_run0.bind (run row27928Orientation.signs 32 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210))).map Grid.toRows)
private def box27928_12_gram60_run32 : Option (Grid 12) := box27928_12_gram60_run32Rows.map Grid.ofRows
private theorem box27928_12_gram60_run32_eq : (box27928_12_gram60_run0.bind (run row27928Orientation.signs 32 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210)) = box27928_12_gram60_run32 := by decide +kernel

private def box27928_12_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram60_run32.bind (run row27928Orientation.signs 31 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a062329140515431))).map Grid.toRows)
private def box27928_12_gram60_run64 : Option (Grid 12) := box27928_12_gram60_run64Rows.map Grid.ofRows
private theorem box27928_12_gram60_run64_eq : (box27928_12_gram60_run32.bind (run row27928Orientation.signs 31 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a062329140515431)) = box27928_12_gram60_run64 := by decide +kernel

private theorem box27928_12_gram60_run : box27928_12_gram59_left.bind (run row27928Orientation.signs 95 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210a2966092a06243913291926152615061602194a021303210a2966092a0623291926121303210a2968691a2913291809192616021219081939261823190312190) = box27928_12_gram60_run64 :=
  run_from_eq row27928Orientation.signs 32 63 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210a2966092a06243913291926152615061602194a021303210a2966092a0623291926121303210a2968691a2913291809192616021219081939261823190312190 box27928_12_gram60_run0_eq (run_from_eq row27928Orientation.signs 32 31 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210 box27928_12_gram60_run32_eq (box27928_12_gram60_run64_eq))

private def box27928_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram60_run64 0 0 1 6 (38791686037799) false).map Grid.toRows)
private def box27928_12_gram60_left : Option (Grid 12) := box27928_12_gram60_leftRows.map Grid.ofRows
private theorem box27928_12_gram60_left_eq : splitChild? row27928Orientation.signs box27928_12_gram60_run64 0 0 1 6 (38791686037799) false = box27928_12_gram60_left := by decide +kernel

private def box27928_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram60_run64 0 0 1 6 (38791686037799) true).map Grid.toRows)
private def box27928_12_gram60_right : Option (Grid 12) := box27928_12_gram60_rightRows.map Grid.ofRows
private theorem box27928_12_gram60_right_eq : splitChild? row27928Orientation.signs box27928_12_gram60_run64 0 0 1 6 (38791686037799) true = box27928_12_gram60_right := by decide +kernel

private def box27928_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram60_left.bind (run row27928Orientation.signs 3 0x869386916351))).map Grid.toRows)
private def box27928_12_gram61_run0 : Option (Grid 12) := box27928_12_gram61_run0Rows.map Grid.ofRows
private theorem box27928_12_gram61_run0_eq : (box27928_12_gram60_left.bind (run row27928Orientation.signs 3 0x869386916351)) = box27928_12_gram61_run0 := by decide +kernel

private theorem box27928_12_gram61_run : box27928_12_gram60_left.bind (run row27928Orientation.signs 3 0x869386916351) = box27928_12_gram61_run0 :=
  box27928_12_gram61_run0_eq

def box27928_12_gram61 : Tree 12 := .close 3 0x869386916351
private theorem box27928_12_gram61_checked : box27928_12_gram61.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram60_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram61_run (by decide +kernel)

private def box27928_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram60_right.bind (run row27928Orientation.signs 32 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051954154318721762194a02130321064a9a2962196716484936092b182a062764286916491439182914291329194615461436192618261603194a0429021303210))).map Grid.toRows)
private def box27928_12_gram62_run0 : Option (Grid 12) := box27928_12_gram62_run0Rows.map Grid.ofRows
private theorem box27928_12_gram62_run0_eq : (box27928_12_gram60_right.bind (run row27928Orientation.signs 32 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051954154318721762194a02130321064a9a2962196716484936092b182a062764286916491439182914291329194615461436192618261603194a0429021303210)) = box27928_12_gram62_run0 := by decide +kernel

private def box27928_12_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram62_run0.bind (run row27928Orientation.signs 32 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051))).map Grid.toRows)
private def box27928_12_gram62_run32 : Option (Grid 12) := box27928_12_gram62_run32Rows.map Grid.ofRows
private theorem box27928_12_gram62_run32_eq : (box27928_12_gram62_run0.bind (run row27928Orientation.signs 32 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051)) = box27928_12_gram62_run32 := by decide +kernel

private def box27928_12_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram62_run32.bind (run row27928Orientation.signs 11 0x90848074849370924391978194814051543154b84398))).map Grid.toRows)
private def box27928_12_gram62_run64 : Option (Grid 12) := box27928_12_gram62_run64Rows.map Grid.ofRows
private theorem box27928_12_gram62_run64_eq : (box27928_12_gram62_run32.bind (run row27928Orientation.signs 11 0x90848074849370924391978194814051543154b84398)) = box27928_12_gram62_run64 := by decide +kernel

private theorem box27928_12_gram62_run : box27928_12_gram60_right.bind (run row27928Orientation.signs 75 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051954154318721762194a02130321064a9a2962196716484936092b182a062764286916491439182914291329194615461436192618261603194a0429021303210) = box27928_12_gram62_run64 :=
  run_from_eq row27928Orientation.signs 32 43 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051954154318721762194a02130321064a9a2962196716484936092b182a062764286916491439182914291329194615461436192618261603194a0429021303210 box27928_12_gram62_run0_eq (run_from_eq row27928Orientation.signs 32 11 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051 box27928_12_gram62_run32_eq (box27928_12_gram62_run64_eq))

def box27928_12_gram62 : Tree 12 := .close 75 0x90848074849370924391978194814051543154b8439884b7b487976471647064859384935092649143919481b4515431872176218521532194a021309520321084b752967164b182a0624391829132918261b4514051954154318721762194a02130321064a9a2962196716484936092b182a062764286916491439182914291329194615461436192618261603194a0429021303210
private theorem box27928_12_gram62_checked : box27928_12_gram62.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram60_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram62_run (by decide +kernel)

def box27928_12_gram60 : Tree 12 := .split 95 0x71a4a162a0623291405154319231602194a0a7402130321060a9a296a062439132919231602194a02130321060a9a296b295a0955092a06232914051543192312130321021309520321060a9a2965296a0954391329192619541602194a052902130952032105296a095a06232915061405195415431602194a021303210a2966092a06243913291926152615061602194a021303210a2966092a0623291926121303210a2968691a2913291809192616021219081939261823190312190 1 6 (38791686037799) box27928_12_gram61 box27928_12_gram62
private theorem box27928_12_gram60_checked : box27928_12_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram59_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram60_run box27928_12_gram60_left_eq box27928_12_gram60_right_eq box27928_12_gram61_checked box27928_12_gram62_checked

private def box27928_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram59_right.bind (run row27928Orientation.signs 4 0x3120219632912190))).map Grid.toRows)
private def box27928_12_gram63_run0 : Option (Grid 12) := box27928_12_gram63_run0Rows.map Grid.ofRows
private theorem box27928_12_gram63_run0_eq : (box27928_12_gram59_right.bind (run row27928Orientation.signs 4 0x3120219632912190)) = box27928_12_gram63_run0 := by decide +kernel

private theorem box27928_12_gram63_run : box27928_12_gram59_right.bind (run row27928Orientation.signs 4 0x3120219632912190) = box27928_12_gram63_run0 :=
  box27928_12_gram63_run0_eq

def box27928_12_gram63 : Tree 12 := .close 4 0x3120219632912190
private theorem box27928_12_gram63_checked : box27928_12_gram63.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram59_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram63_run (by decide +kernel)

def box27928_12_gram59 : Tree 12 := .split 2 0x54616031 1 9 (137025861352442) box27928_12_gram60 box27928_12_gram63
private theorem box27928_12_gram59_checked : box27928_12_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram58_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram59_run box27928_12_gram59_left_eq box27928_12_gram59_right_eq box27928_12_gram60_checked box27928_12_gram63_checked

private def box27928_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram58_right.bind (run row27928Orientation.signs 5 0x91209210219691629261))).map Grid.toRows)
private def box27928_12_gram64_run0 : Option (Grid 12) := box27928_12_gram64_run0Rows.map Grid.ofRows
private theorem box27928_12_gram64_run0_eq : (box27928_12_gram58_right.bind (run row27928Orientation.signs 5 0x91209210219691629261)) = box27928_12_gram64_run0 := by decide +kernel

private theorem box27928_12_gram64_run : box27928_12_gram58_right.bind (run row27928Orientation.signs 5 0x91209210219691629261) = box27928_12_gram64_run0 :=
  box27928_12_gram64_run0_eq

def box27928_12_gram64 : Tree 12 := .close 5 0x91209210219691629261
private theorem box27928_12_gram64_checked : box27928_12_gram64.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram64_run (by decide +kernel)

def box27928_12_gram58 : Tree 12 := .split 2 0x21909031 1 6 (50995210591140) box27928_12_gram59 box27928_12_gram64
private theorem box27928_12_gram58_checked : box27928_12_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram57_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram58_run box27928_12_gram58_left_eq box27928_12_gram58_right_eq box27928_12_gram59_checked box27928_12_gram64_checked

private def box27928_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram57_right.bind (run row27928Orientation.signs 4 0x3120219632959531))).map Grid.toRows)
private def box27928_12_gram65_run0 : Option (Grid 12) := box27928_12_gram65_run0Rows.map Grid.ofRows
private theorem box27928_12_gram65_run0_eq : (box27928_12_gram57_right.bind (run row27928Orientation.signs 4 0x3120219632959531)) = box27928_12_gram65_run0 := by decide +kernel

private theorem box27928_12_gram65_run : box27928_12_gram57_right.bind (run row27928Orientation.signs 4 0x3120219632959531) = box27928_12_gram65_run0 :=
  box27928_12_gram65_run0_eq

def box27928_12_gram65 : Tree 12 := .close 4 0x3120219632959531
private theorem box27928_12_gram65_checked : box27928_12_gram65.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram57_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram65_run (by decide +kernel)

def box27928_12_gram57 : Tree 12 := .split 0 0x0 1 9 (158300510121777) box27928_12_gram58 box27928_12_gram65
private theorem box27928_12_gram57_checked : box27928_12_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram56_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram57_run box27928_12_gram57_left_eq box27928_12_gram57_right_eq box27928_12_gram58_checked box27928_12_gram65_checked

private def box27928_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram56_right.bind (run row27928Orientation.signs 2 0x31202196))).map Grid.toRows)
private def box27928_12_gram66_run0 : Option (Grid 12) := box27928_12_gram66_run0Rows.map Grid.ofRows
private theorem box27928_12_gram66_run0_eq : (box27928_12_gram56_right.bind (run row27928Orientation.signs 2 0x31202196)) = box27928_12_gram66_run0 := by decide +kernel

private theorem box27928_12_gram66_run : box27928_12_gram56_right.bind (run row27928Orientation.signs 2 0x31202196) = box27928_12_gram66_run0 :=
  box27928_12_gram66_run0_eq

def box27928_12_gram66 : Tree 12 := .close 2 0x31202196
private theorem box27928_12_gram66_checked : box27928_12_gram66.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram66_run (by decide +kernel)

def box27928_12_gram56 : Tree 12 := .split 2 0x52969531 1 6 (75402259697823) box27928_12_gram57 box27928_12_gram66
theorem box27928_12_gram56_checked : box27928_12_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram56_run box27928_12_gram56_left_eq box27928_12_gram56_right_eq box27928_12_gram57_checked box27928_12_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
