module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box11.Bounds

/-! # Gram checks for row 21995 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_11_gram264_run : box21995_11_gram242_right.bind (run row21995Orientation.signs 0 0x0) = box21995_11_gram242_right :=
  run_from_zero row21995Orientation.signs 0 box21995_11_gram242_right

private def box21995_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram242_right 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box21995_11_gram264_left : Option (Grid 12) := box21995_11_gram264_leftRows.map Grid.ofRows
private theorem box21995_11_gram264_left_eq : splitChild? row21995Orientation.signs box21995_11_gram242_right 0 0 0 5 (197479361566427) false = box21995_11_gram264_left := by decide +kernel

private def box21995_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram242_right 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box21995_11_gram264_right : Option (Grid 12) := box21995_11_gram264_rightRows.map Grid.ofRows
private theorem box21995_11_gram264_right_eq : splitChild? row21995Orientation.signs box21995_11_gram242_right 0 0 0 5 (197479361566427) true = box21995_11_gram264_right := by decide +kernel

private def box21995_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram264_left.bind (run row21995Orientation.signs 4 0x7385325021505310))).map Grid.toRows)
private def box21995_11_gram265_run0 : Option (Grid 12) := box21995_11_gram265_run0Rows.map Grid.ofRows
private theorem box21995_11_gram265_run0_eq : (box21995_11_gram264_left.bind (run row21995Orientation.signs 4 0x7385325021505310)) = box21995_11_gram265_run0 := by decide +kernel

private theorem box21995_11_gram265_run : box21995_11_gram264_left.bind (run row21995Orientation.signs 4 0x7385325021505310) = box21995_11_gram265_run0 :=
  box21995_11_gram265_run0_eq

private def box21995_11_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram265_run0 0 0 1 11 (131844377245246) false).map Grid.toRows)
private def box21995_11_gram265_left : Option (Grid 12) := box21995_11_gram265_leftRows.map Grid.ofRows
private theorem box21995_11_gram265_left_eq : splitChild? row21995Orientation.signs box21995_11_gram265_run0 0 0 1 11 (131844377245246) false = box21995_11_gram265_left := by decide +kernel

private def box21995_11_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram265_run0 0 0 1 11 (131844377245246) true).map Grid.toRows)
private def box21995_11_gram265_right : Option (Grid 12) := box21995_11_gram265_rightRows.map Grid.ofRows
private theorem box21995_11_gram265_right_eq : splitChild? row21995Orientation.signs box21995_11_gram265_run0 0 0 1 11 (131844377245246) true = box21995_11_gram265_right := by decide +kernel

private def box21995_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram265_left.bind (run row21995Orientation.signs 8 0xa1b960b291b0b690b253b351b251b051))).map Grid.toRows)
private def box21995_11_gram266_run0 : Option (Grid 12) := box21995_11_gram266_run0Rows.map Grid.ofRows
private theorem box21995_11_gram266_run0_eq : (box21995_11_gram265_left.bind (run row21995Orientation.signs 8 0xa1b960b291b0b690b253b351b251b051)) = box21995_11_gram266_run0 := by decide +kernel

private theorem box21995_11_gram266_run : box21995_11_gram265_left.bind (run row21995Orientation.signs 8 0xa1b960b291b0b690b253b351b251b051) = box21995_11_gram266_run0 :=
  box21995_11_gram266_run0_eq

private def box21995_11_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram266_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram266_left : Option (Grid 12) := box21995_11_gram266_leftRows.map Grid.ofRows
private theorem box21995_11_gram266_left_eq : splitChild? row21995Orientation.signs box21995_11_gram266_run0 0 0 0 5 (192108485338787) false = box21995_11_gram266_left := by decide +kernel

private def box21995_11_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram266_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram266_right : Option (Grid 12) := box21995_11_gram266_rightRows.map Grid.ofRows
private theorem box21995_11_gram266_right_eq : splitChild? row21995Orientation.signs box21995_11_gram266_run0 0 0 0 5 (192108485338787) true = box21995_11_gram266_right := by decide +kernel

private def box21995_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram266_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a09760b27052b7327532a0914091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2753271327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram267_run0 : Option (Grid 12) := box21995_11_gram267_run0Rows.map Grid.ofRows
private theorem box21995_11_gram267_run0_eq : (box21995_11_gram266_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a09760b27052b7327532a0914091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2753271327032b351b251b051325021505310)) = box21995_11_gram267_run0 := by decide +kernel

private def box21995_11_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram267_run0.bind (run row21995Orientation.signs 24 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a097))).map Grid.toRows)
private def box21995_11_gram267_run32 : Option (Grid 12) := box21995_11_gram267_run32Rows.map Grid.ofRows
private theorem box21995_11_gram267_run32_eq : (box21995_11_gram267_run0.bind (run row21995Orientation.signs 24 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a097)) = box21995_11_gram267_run32 := by decide +kernel

private theorem box21995_11_gram267_run : box21995_11_gram266_left.bind (run row21995Orientation.signs 56 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a09760b27052b7327532a0914091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2753271327032b351b251b051325021505310) = box21995_11_gram267_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a09760b27052b7327532a0914091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2753271327032b351b251b051325021505310 box21995_11_gram267_run0_eq (box21995_11_gram267_run32_eq)

def box21995_11_gram267 : Tree 12 := .close 56 0xb1a7a197b7a471a4a194749194719741b460946074ba97b87194a1644091a6b061b0b690b4609460b72074ba97b8a09760b27052b7327532a0914091978191b0b690b4909460b72071203210a0b997b8738598b39083b2538053a0b260b2753271327032b351b251b051325021505310
private theorem box21995_11_gram267_checked : box21995_11_gram267.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram266_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram267_run (by decide +kernel)

private def box21995_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram266_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460b72097b860b27052b73275327132a091409191b0b6909460b72071203210a0b9738598b39083b2538053a0b260b275327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_11_gram268_run0 : Option (Grid 12) := box21995_11_gram268_run0Rows.map Grid.ofRows
private theorem box21995_11_gram268_run0_eq : (box21995_11_gram266_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460b72097b860b27052b73275327132a091409191b0b6909460b72071203210a0b9738598b39083b2538053a0b260b275327032b351b251b051b690325021505310)) = box21995_11_gram268_run0 := by decide +kernel

private def box21995_11_gram268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram268_run0.bind (run row21995Orientation.signs 20 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460))).map Grid.toRows)
private def box21995_11_gram268_run32 : Option (Grid 12) := box21995_11_gram268_run32Rows.map Grid.ofRows
private theorem box21995_11_gram268_run32_eq : (box21995_11_gram268_run0.bind (run row21995Orientation.signs 20 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460)) = box21995_11_gram268_run32 := by decide +kernel

private theorem box21995_11_gram268_run : box21995_11_gram266_right.bind (run row21995Orientation.signs 52 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460b72097b860b27052b73275327132a091409191b0b6909460b72071203210a0b9738598b39083b2538053a0b260b275327032b351b251b051b690325021505310) = box21995_11_gram268_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460b72097b860b27052b73275327132a091409191b0b6909460b72071203210a0b9738598b39083b2538053a0b260b275327032b351b251b051b690325021505310 box21995_11_gram268_run0_eq (box21995_11_gram268_run32_eq)

def box21995_11_gram268 : Tree 12 := .close 52 0xb1a7a197b7a471a4a194a16474919741a6b061b0b690b460946074baa09760b24091b690b4609460b72097b860b27052b73275327132a091409191b0b6909460b72071203210a0b9738598b39083b2538053a0b260b275327032b351b251b051b690325021505310
private theorem box21995_11_gram268_checked : box21995_11_gram268.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram266_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram268_run (by decide +kernel)

def box21995_11_gram266 : Tree 12 := .split 8 0xa1b960b291b0b690b253b351b251b051 0 5 (192108485338787) box21995_11_gram267 box21995_11_gram268
private theorem box21995_11_gram266_checked : box21995_11_gram266.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram265_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram266_run box21995_11_gram266_left_eq box21995_11_gram266_right_eq box21995_11_gram267_checked box21995_11_gram268_checked

private def box21995_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram265_right.bind (run row21995Orientation.signs 8 0x60b2b69060b2b690a1b9b253b351b051))).map Grid.toRows)
private def box21995_11_gram269_run0 : Option (Grid 12) := box21995_11_gram269_run0Rows.map Grid.ofRows
private theorem box21995_11_gram269_run0_eq : (box21995_11_gram265_right.bind (run row21995Orientation.signs 8 0x60b2b69060b2b690a1b9b253b351b051)) = box21995_11_gram269_run0 := by decide +kernel

private theorem box21995_11_gram269_run : box21995_11_gram265_right.bind (run row21995Orientation.signs 8 0x60b2b69060b2b690a1b9b253b351b051) = box21995_11_gram269_run0 :=
  box21995_11_gram269_run0_eq

private def box21995_11_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram269_run0 0 0 0 5 (192108485338787) false).map Grid.toRows)
private def box21995_11_gram269_left : Option (Grid 12) := box21995_11_gram269_leftRows.map Grid.ofRows
private theorem box21995_11_gram269_left_eq : splitChild? row21995Orientation.signs box21995_11_gram269_run0 0 0 0 5 (192108485338787) false = box21995_11_gram269_left := by decide +kernel

private def box21995_11_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram269_run0 0 0 0 5 (192108485338787) true).map Grid.toRows)
private def box21995_11_gram269_right : Option (Grid 12) := box21995_11_gram269_rightRows.map Grid.ofRows
private theorem box21995_11_gram269_right_eq : splitChild? row21995Orientation.signs box21995_11_gram269_run0 0 0 0 5 (192108485338787) true = box21995_11_gram269_right := by decide +kernel

private def box21995_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram269_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074baa197a09760b27052b732753271324091978191b0b690b49094607120321097b8738598b39083b253805360b271327032a0b190b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram270_run0 : Option (Grid 12) := box21995_11_gram270_run0Rows.map Grid.ofRows
private theorem box21995_11_gram270_run0_eq : (box21995_11_gram269_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074baa197a09760b27052b732753271324091978191b0b690b49094607120321097b8738598b39083b253805360b271327032a0b190b1b351b251b051325021505310)) = box21995_11_gram270_run0 := by decide +kernel

private def box21995_11_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram270_run0.bind (run row21995Orientation.signs 14 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074ba))).map Grid.toRows)
private def box21995_11_gram270_run32 : Option (Grid 12) := box21995_11_gram270_run32Rows.map Grid.ofRows
private theorem box21995_11_gram270_run32_eq : (box21995_11_gram270_run0.bind (run row21995Orientation.signs 14 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074ba)) = box21995_11_gram270_run32 := by decide +kernel

private theorem box21995_11_gram270_run : box21995_11_gram269_left.bind (run row21995Orientation.signs 46 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074baa197a09760b27052b732753271324091978191b0b690b49094607120321097b8738598b39083b253805360b271327032a0b190b1b351b251b051325021505310) = box21995_11_gram270_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074baa197a09760b27052b732753271324091978191b0b690b49094607120321097b8738598b39083b253805360b271327032a0b190b1b351b251b051325021505310 box21995_11_gram270_run0_eq (box21995_11_gram270_run32_eq)

def box21995_11_gram270 : Tree 12 := .close 46 0xb1a7a197b7a471a4a194a16474919741a6b06190b4609460b72074baa197a09760b27052b732753271324091978191b0b690b49094607120321097b8738598b39083b253805360b271327032a0b190b1b351b251b051325021505310
private theorem box21995_11_gram270_checked : box21995_11_gram270.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram269_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram270_run (by decide +kernel)

private def box21995_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram269_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a09760b27052b732753271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b253805360b2b73271327032b351b251b051b690325021505310))).map Grid.toRows)
private def box21995_11_gram271_run0 : Option (Grid 12) := box21995_11_gram271_run0Rows.map Grid.ofRows
private theorem box21995_11_gram271_run0_eq : (box21995_11_gram269_right.bind (run row21995Orientation.signs 32 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a09760b27052b732753271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b253805360b2b73271327032b351b251b051b690325021505310)) = box21995_11_gram271_run0 := by decide +kernel

private def box21995_11_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram271_run0.bind (run row21995Orientation.signs 17 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a097))).map Grid.toRows)
private def box21995_11_gram271_run32 : Option (Grid 12) := box21995_11_gram271_run32Rows.map Grid.ofRows
private theorem box21995_11_gram271_run32_eq : (box21995_11_gram271_run0.bind (run row21995Orientation.signs 17 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a097)) = box21995_11_gram271_run32 := by decide +kernel

private theorem box21995_11_gram271_run : box21995_11_gram269_right.bind (run row21995Orientation.signs 49 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a09760b27052b732753271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b253805360b2b73271327032b351b251b051b690325021505310) = box21995_11_gram271_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a09760b27052b732753271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b253805360b2b73271327032b351b251b051b690325021505310 box21995_11_gram271_run0_eq (box21995_11_gram271_run32_eq)

def box21995_11_gram271 : Tree 12 := .close 49 0xb1a7a197b7a471a4a194a1647491a6b061b0b4a0b4609460b72074baa1b997b8a09760b27052b732753271324091978191b0b690b4909460b72071203210a0b997b8738598b39083b253805360b2b73271327032b351b251b051b690325021505310
private theorem box21995_11_gram271_checked : box21995_11_gram271.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram269_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram271_run (by decide +kernel)

def box21995_11_gram269 : Tree 12 := .split 8 0x60b2b69060b2b690a1b9b253b351b051 0 5 (192108485338787) box21995_11_gram270 box21995_11_gram271
private theorem box21995_11_gram269_checked : box21995_11_gram269.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram265_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram269_run box21995_11_gram269_left_eq box21995_11_gram269_right_eq box21995_11_gram270_checked box21995_11_gram271_checked

def box21995_11_gram265 : Tree 12 := .split 4 0x7385325021505310 1 11 (131844377245246) box21995_11_gram266 box21995_11_gram269
private theorem box21995_11_gram265_checked : box21995_11_gram265.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram264_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram265_run box21995_11_gram265_left_eq box21995_11_gram265_right_eq box21995_11_gram266_checked box21995_11_gram269_checked

private def box21995_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram264_right.bind (run row21995Orientation.signs 11 0x32102153703232107385908321538053325021505310))).map Grid.toRows)
private def box21995_11_gram272_run0 : Option (Grid 12) := box21995_11_gram272_run0Rows.map Grid.ofRows
private theorem box21995_11_gram272_run0_eq : (box21995_11_gram264_right.bind (run row21995Orientation.signs 11 0x32102153703232107385908321538053325021505310)) = box21995_11_gram272_run0 := by decide +kernel

private theorem box21995_11_gram272_run : box21995_11_gram264_right.bind (run row21995Orientation.signs 11 0x32102153703232107385908321538053325021505310) = box21995_11_gram272_run0 :=
  box21995_11_gram272_run0_eq

private def box21995_11_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram272_run0 0 0 1 11 (131844377245246) false).map Grid.toRows)
private def box21995_11_gram272_left : Option (Grid 12) := box21995_11_gram272_leftRows.map Grid.ofRows
private theorem box21995_11_gram272_left_eq : splitChild? row21995Orientation.signs box21995_11_gram272_run0 0 0 1 11 (131844377245246) false = box21995_11_gram272_left := by decide +kernel

private def box21995_11_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram272_run0 0 0 1 11 (131844377245246) true).map Grid.toRows)
private def box21995_11_gram272_right : Option (Grid 12) := box21995_11_gram272_rightRows.map Grid.ofRows
private theorem box21995_11_gram272_right_eq : splitChild? row21995Orientation.signs box21995_11_gram272_run0 0 0 1 11 (131844377245246) true = box21995_11_gram272_right := by decide +kernel

private def box21995_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram272_left.bind (run row21995Orientation.signs 14 0xb69060b2b69060b2b690a1b960b291b0b69080b3b253b351b251b051))).map Grid.toRows)
private def box21995_11_gram273_run0 : Option (Grid 12) := box21995_11_gram273_run0Rows.map Grid.ofRows
private theorem box21995_11_gram273_run0_eq : (box21995_11_gram272_left.bind (run row21995Orientation.signs 14 0xb69060b2b69060b2b690a1b960b291b0b69080b3b253b351b251b051)) = box21995_11_gram273_run0 := by decide +kernel

private theorem box21995_11_gram273_run : box21995_11_gram272_left.bind (run row21995Orientation.signs 14 0xb69060b2b69060b2b690a1b960b291b0b69080b3b253b351b251b051) = box21995_11_gram273_run0 :=
  box21995_11_gram273_run0_eq

private def box21995_11_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram273_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram273_left : Option (Grid 12) := box21995_11_gram273_leftRows.map Grid.ofRows
private theorem box21995_11_gram273_left_eq : splitChild? row21995Orientation.signs box21995_11_gram273_run0 0 0 0 5 (202850237794067) false = box21995_11_gram273_left := by decide +kernel

private def box21995_11_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram273_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram273_right : Option (Grid 12) := box21995_11_gram273_rightRows.map Grid.ofRows
private theorem box21995_11_gram273_right_eq : splitChild? row21995Orientation.signs box21995_11_gram273_run0 0 0 0 5 (202850237794067) true = box21995_11_gram273_right := by decide +kernel

private def box21995_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram273_left.bind (run row21995Orientation.signs 32 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720a1b9a097a2b360b2b732a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b27132b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram274_run0 : Option (Grid 12) := box21995_11_gram274_run0Rows.map Grid.ofRows
private theorem box21995_11_gram274_run0_eq : (box21995_11_gram273_left.bind (run row21995Orientation.signs 32 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720a1b9a097a2b360b2b732a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b27132b351b251b051325021505310)) = box21995_11_gram274_run0 := by decide +kernel

private def box21995_11_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram274_run0.bind (run row21995Orientation.signs 14 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720))).map Grid.toRows)
private def box21995_11_gram274_run32 : Option (Grid 12) := box21995_11_gram274_run32Rows.map Grid.ofRows
private theorem box21995_11_gram274_run32_eq : (box21995_11_gram274_run0.bind (run row21995Orientation.signs 14 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720)) = box21995_11_gram274_run32 := by decide +kernel

private theorem box21995_11_gram274_run : box21995_11_gram273_left.bind (run row21995Orientation.signs 46 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720a1b9a097a2b360b2b732a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b27132b351b251b051325021505310) = box21995_11_gram274_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720a1b9a097a2b360b2b732a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b27132b351b251b051325021505310 box21995_11_gram274_run0_eq (box21995_11_gram274_run32_eq)

def box21995_11_gram274 : Tree 12 := .close 46 0xa352a532a5b1a2b1a27171baa194a164a3b061b0b690a6909460b720a1b9a097a2b360b2b732a0914091978191b0b690946071203210a3b9a0b997b8738598b39083b753b25381538053a0b260b27132b351b251b051325021505310
private theorem box21995_11_gram274_checked : box21995_11_gram274.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram273_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram274_run (by decide +kernel)

private def box21995_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram273_right.bind (run row21995Orientation.signs 32 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460946074ba97b8908360b2b7327132a091409191b0b690b4909460b72071203210738598b385b380b39083b2538053a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_11_gram275_run0 : Option (Grid 12) := box21995_11_gram275_run0Rows.map Grid.ofRows
private theorem box21995_11_gram275_run0_eq : (box21995_11_gram273_right.bind (run row21995Orientation.signs 32 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460946074ba97b8908360b2b7327132a091409191b0b690b4909460b72071203210738598b385b380b39083b2538053a0b260b27532b351b251b051325021505310)) = box21995_11_gram275_run0 := by decide +kernel

private def box21995_11_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram275_run0.bind (run row21995Orientation.signs 18 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460))).map Grid.toRows)
private def box21995_11_gram275_run32 : Option (Grid 12) := box21995_11_gram275_run32Rows.map Grid.ofRows
private theorem box21995_11_gram275_run32_eq : (box21995_11_gram275_run0.bind (run row21995Orientation.signs 18 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460)) = box21995_11_gram275_run32 := by decide +kernel

private theorem box21995_11_gram275_run : box21995_11_gram273_right.bind (run row21995Orientation.signs 50 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460946074ba97b8908360b2b7327132a091409191b0b690b4909460b72071203210738598b385b380b39083b2538053a0b260b27532b351b251b051325021505310) = box21995_11_gram275_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460946074ba97b8908360b2b7327132a091409191b0b690b4909460b72071203210738598b385b380b39083b2538053a0b260b27532b351b251b051325021505310 box21995_11_gram275_run0_eq (box21995_11_gram275_run32_eq)

def box21995_11_gram275 : Tree 12 := .close 50 0x9740971074ba91ba71ba70a9a197b7a497a471a4a194a094a1647491409161b0a690b460946074ba97b8908360b2b7327132a091409191b0b690b4909460b72071203210738598b385b380b39083b2538053a0b260b27532b351b251b051325021505310
private theorem box21995_11_gram275_checked : box21995_11_gram275.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram273_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram275_run (by decide +kernel)

def box21995_11_gram273 : Tree 12 := .split 14 0xb69060b2b69060b2b690a1b960b291b0b69080b3b253b351b251b051 0 5 (202850237794067) box21995_11_gram274 box21995_11_gram275
private theorem box21995_11_gram273_checked : box21995_11_gram273.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram272_left = true :=
  Tree.checkToFrom_split_eq box21995_11_gram273_run box21995_11_gram273_left_eq box21995_11_gram273_right_eq box21995_11_gram274_checked box21995_11_gram275_checked

private def box21995_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram272_right.bind (run row21995Orientation.signs 27 0x409194604091b690946060b24091b690946060b24091b690946060b24091b69060b2b6909460a1b960b291b0b690b720b253b351b051))).map Grid.toRows)
private def box21995_11_gram276_run0 : Option (Grid 12) := box21995_11_gram276_run0Rows.map Grid.ofRows
private theorem box21995_11_gram276_run0_eq : (box21995_11_gram272_right.bind (run row21995Orientation.signs 27 0x409194604091b690946060b24091b690946060b24091b690946060b24091b69060b2b6909460a1b960b291b0b690b720b253b351b051)) = box21995_11_gram276_run0 := by decide +kernel

private theorem box21995_11_gram276_run : box21995_11_gram272_right.bind (run row21995Orientation.signs 27 0x409194604091b690946060b24091b690946060b24091b690946060b24091b69060b2b6909460a1b960b291b0b690b720b253b351b051) = box21995_11_gram276_run0 :=
  box21995_11_gram276_run0_eq

private def box21995_11_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram276_run0 0 0 0 5 (202850237794067) false).map Grid.toRows)
private def box21995_11_gram276_left : Option (Grid 12) := box21995_11_gram276_leftRows.map Grid.ofRows
private theorem box21995_11_gram276_left_eq : splitChild? row21995Orientation.signs box21995_11_gram276_run0 0 0 0 5 (202850237794067) false = box21995_11_gram276_left := by decide +kernel

private def box21995_11_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_11_gram276_run0 0 0 0 5 (202850237794067) true).map Grid.toRows)
private def box21995_11_gram276_right : Option (Grid 12) := box21995_11_gram276_rightRows.map Grid.ofRows
private theorem box21995_11_gram276_right_eq : splitChild? row21995Orientation.signs box21995_11_gram276_run0 0 0 0 5 (202850237794067) true = box21995_11_gram276_right := by decide +kernel

private def box21995_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram276_left.bind (run row21995Orientation.signs 32 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b184917491a091409191b0b690b490b46094607120321074baa3b997b8738598b39083b753b25381538053a0b260b275324091b351b251b051b4609460325021505310))).map Grid.toRows)
private def box21995_11_gram277_run0 : Option (Grid 12) := box21995_11_gram277_run0Rows.map Grid.ofRows
private theorem box21995_11_gram277_run0_eq : (box21995_11_gram276_left.bind (run row21995Orientation.signs 32 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b184917491a091409191b0b690b490b46094607120321074baa3b997b8738598b39083b753b25381538053a0b260b275324091b351b251b051b4609460325021505310)) = box21995_11_gram277_run0 := by decide +kernel

private def box21995_11_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram277_run0.bind (run row21995Orientation.signs 28 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b18491))).map Grid.toRows)
private def box21995_11_gram277_run32 : Option (Grid 12) := box21995_11_gram277_run32Rows.map Grid.ofRows
private theorem box21995_11_gram277_run32_eq : (box21995_11_gram277_run0.bind (run row21995Orientation.signs 28 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b18491)) = box21995_11_gram277_run32 := by decide +kernel

private theorem box21995_11_gram277_run : box21995_11_gram276_left.bind (run row21995Orientation.signs 60 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b184917491a091409191b0b690b490b46094607120321074baa3b997b8738598b39083b753b25381538053a0b260b275324091b351b251b051b4609460325021505310) = box21995_11_gram277_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b184917491a091409191b0b690b490b46094607120321074baa3b997b8738598b39083b753b25381538053a0b260b275324091b351b251b051b4609460325021505310 box21995_11_gram277_run0_eq (box21995_11_gram277_run32_eq)

def box21995_11_gram277 : Tree 12 := .close 60 0xa18771b5b7a471a4a194a164a854a5b154b184917491978161b0b4a0a690b460946074baa1b9a09784757194a5b360b2b732703254b184917491a091409191b0b690b490b46094607120321074baa3b997b8738598b39083b753b25381538053a0b260b275324091b351b251b051b4609460325021505310
private theorem box21995_11_gram277_checked : box21995_11_gram277.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram276_left = true :=
  Tree.checkToFrom_close_eq box21995_11_gram277_run (by decide +kernel)

private def box21995_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram276_right.bind (run row21995Orientation.signs 32 0x974197a094a0a9609460a64074ba70a997b8a097a094908360b2b732a091409191b0b690b4909460b7207120321097b8738598b385b380b39083b753b2538053a0b260b2b351b251b05121505310))).map Grid.toRows)
private def box21995_11_gram278_run0 : Option (Grid 12) := box21995_11_gram278_run0Rows.map Grid.ofRows
private theorem box21995_11_gram278_run0_eq : (box21995_11_gram276_right.bind (run row21995Orientation.signs 32 0x974197a094a0a9609460a64074ba70a997b8a097a094908360b2b732a091409191b0b690b4909460b7207120321097b8738598b385b380b39083b753b2538053a0b260b2b351b251b05121505310)) = box21995_11_gram278_run0 := by decide +kernel

private def box21995_11_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_11_gram278_run0.bind (run row21995Orientation.signs 7 0x974197a094a0a9609460a64074ba))).map Grid.toRows)
private def box21995_11_gram278_run32 : Option (Grid 12) := box21995_11_gram278_run32Rows.map Grid.ofRows
private theorem box21995_11_gram278_run32_eq : (box21995_11_gram278_run0.bind (run row21995Orientation.signs 7 0x974197a094a0a9609460a64074ba)) = box21995_11_gram278_run32 := by decide +kernel

private theorem box21995_11_gram278_run : box21995_11_gram276_right.bind (run row21995Orientation.signs 39 0x974197a094a0a9609460a64074ba70a997b8a097a094908360b2b732a091409191b0b690b4909460b7207120321097b8738598b385b380b39083b753b2538053a0b260b2b351b251b05121505310) = box21995_11_gram278_run32 :=
  run_from_eq row21995Orientation.signs 32 7 0x974197a094a0a9609460a64074ba70a997b8a097a094908360b2b732a091409191b0b690b4909460b7207120321097b8738598b385b380b39083b753b2538053a0b260b2b351b251b05121505310 box21995_11_gram278_run0_eq (box21995_11_gram278_run32_eq)

def box21995_11_gram278 : Tree 12 := .close 39 0x974197a094a0a9609460a64074ba70a997b8a097a094908360b2b732a091409191b0b690b4909460b7207120321097b8738598b385b380b39083b753b2538053a0b260b2b351b251b05121505310
private theorem box21995_11_gram278_checked : box21995_11_gram278.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram276_right = true :=
  Tree.checkToFrom_close_eq box21995_11_gram278_run (by decide +kernel)

def box21995_11_gram276 : Tree 12 := .split 27 0x409194604091b690946060b24091b690946060b24091b690946060b24091b69060b2b6909460a1b960b291b0b690b720b253b351b051 0 5 (202850237794067) box21995_11_gram277 box21995_11_gram278
private theorem box21995_11_gram276_checked : box21995_11_gram276.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram272_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram276_run box21995_11_gram276_left_eq box21995_11_gram276_right_eq box21995_11_gram277_checked box21995_11_gram278_checked

def box21995_11_gram272 : Tree 12 := .split 11 0x32102153703232107385908321538053325021505310 1 11 (131844377245246) box21995_11_gram273 box21995_11_gram276
private theorem box21995_11_gram272_checked : box21995_11_gram272.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram264_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram272_run box21995_11_gram272_left_eq box21995_11_gram272_right_eq box21995_11_gram273_checked box21995_11_gram276_checked

def box21995_11_gram264 : Tree 12 := .split 0 0x0 0 5 (197479361566427) box21995_11_gram265 box21995_11_gram272
theorem box21995_11_gram264_checked : box21995_11_gram264.checkToFrom row21995Orientation.signs (fun _ => false) box21995_11_gram242_right = true :=
  Tree.checkToFrom_split_eq box21995_11_gram264_run box21995_11_gram264_left_eq box21995_11_gram264_right_eq box21995_11_gram265_checked box21995_11_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
