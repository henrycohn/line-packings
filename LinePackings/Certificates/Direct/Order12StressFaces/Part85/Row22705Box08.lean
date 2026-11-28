module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22705Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22705 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22705_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22705Pattern row22705Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22705_8_start : Option (Grid 12) := box22705_8_startRows.map Grid.ofRows
private theorem box22705_8_start_eq : (some (angleStart row22705Pattern row22705Cuts (207851678114774, 208221114021707))) = box22705_8_start := by decide +kernel

private def box22705_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_start.bind (run row22705Orientation.signs 22 0x738521535371503121303210738595a3215332105371502164902130321064a9738521855371827173514390))).map Grid.toRows)
private def box22705_8_gram0_run0 : Option (Grid 12) := box22705_8_gram0_run0Rows.map Grid.ofRows
private theorem box22705_8_gram0_run0_eq : (box22705_8_start.bind (run row22705Orientation.signs 22 0x738521535371503121303210738595a3215332105371502164902130321064a9738521855371827173514390)) = box22705_8_gram0_run0 := by decide +kernel

private theorem box22705_8_gram0_run : box22705_8_start.bind (run row22705Orientation.signs 22 0x738521535371503121303210738595a3215332105371502164902130321064a9738521855371827173514390) = box22705_8_gram0_run0 :=
  box22705_8_gram0_run0_eq

private def box22705_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram0_run0 0 0 4 8 (-119920735672641) false).map Grid.toRows)
private def box22705_8_gram0_left : Option (Grid 12) := box22705_8_gram0_leftRows.map Grid.ofRows
private theorem box22705_8_gram0_left_eq : splitChild? row22705Orientation.signs box22705_8_gram0_run0 0 0 4 8 (-119920735672641) false = box22705_8_gram0_left := by decide +kernel

private def box22705_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram0_run0 0 0 4 8 (-119920735672641) true).map Grid.toRows)
private def box22705_8_gram0_right : Option (Grid 12) := box22705_8_gram0_rightRows.map Grid.ofRows
private theorem box22705_8_gram0_right_eq : splitChild? row22705Orientation.signs box22705_8_gram0_run0 0 0 4 8 (-119920735672641) true = box22705_8_gram0_right := by decide +kernel

private def box22705_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram0_left.bind (run row22705Orientation.signs 16 0xa051a25332102153321042877532a132827121303210a2532153321021303210))).map Grid.toRows)
private def box22705_8_gram1_run0 : Option (Grid 12) := box22705_8_gram1_run0Rows.map Grid.ofRows
private theorem box22705_8_gram1_run0_eq : (box22705_8_gram0_left.bind (run row22705Orientation.signs 16 0xa051a25332102153321042877532a132827121303210a2532153321021303210)) = box22705_8_gram1_run0 := by decide +kernel

private theorem box22705_8_gram1_run : box22705_8_gram0_left.bind (run row22705Orientation.signs 16 0xa051a25332102153321042877532a132827121303210a2532153321021303210) = box22705_8_gram1_run0 :=
  box22705_8_gram1_run0_eq

private def box22705_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram1_run0 0 0 3 4 (88430061072652) false).map Grid.toRows)
private def box22705_8_gram1_left : Option (Grid 12) := box22705_8_gram1_leftRows.map Grid.ofRows
private theorem box22705_8_gram1_left_eq : splitChild? row22705Orientation.signs box22705_8_gram1_run0 0 0 3 4 (88430061072652) false = box22705_8_gram1_left := by decide +kernel

private def box22705_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram1_run0 0 0 3 4 (88430061072652) true).map Grid.toRows)
private def box22705_8_gram1_right : Option (Grid 12) := box22705_8_gram1_rightRows.map Grid.ofRows
private theorem box22705_8_gram1_right_eq : splitChild? row22705Orientation.signs box22705_8_gram1_run0 0 0 3 4 (88430061072652) true = box22705_8_gram1_right := by decide +kernel

private def box22705_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram1_left.bind (run row22705Orientation.signs 32 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8b296a095b974985397539143a0439043954192a064904390a940a6408430b4a8a095809398539143a04390438451405195416490439054a34093914390435431))).map Grid.toRows)
private def box22705_8_gram2_run0 : Option (Grid 12) := box22705_8_gram2_run0Rows.map Grid.ofRows
private theorem box22705_8_gram2_run0_eq : (box22705_8_gram1_left.bind (run row22705Orientation.signs 32 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8b296a095b974985397539143a0439043954192a064904390a940a6408430b4a8a095809398539143a04390438451405195416490439054a34093914390435431)) = box22705_8_gram2_run0 := by decide +kernel

private def box22705_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram2_run0.bind (run row22705Orientation.signs 32 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8))).map Grid.toRows)
private def box22705_8_gram2_run32 : Option (Grid 12) := box22705_8_gram2_run32Rows.map Grid.ofRows
private theorem box22705_8_gram2_run32_eq : (box22705_8_gram2_run0.bind (run row22705Orientation.signs 32 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8)) = box22705_8_gram2_run32 := by decide +kernel

private def box22705_8_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram2_run32.bind (run row22705Orientation.signs 32 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086ba))).map Grid.toRows)
private def box22705_8_gram2_run64 : Option (Grid 12) := box22705_8_gram2_run64Rows.map Grid.ofRows
private theorem box22705_8_gram2_run64_eq : (box22705_8_gram2_run32.bind (run row22705Orientation.signs 32 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086ba)) = box22705_8_gram2_run64 := by decide +kernel

private def box22705_8_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram2_run64.bind (run row22705Orientation.signs 29 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086ba))).map Grid.toRows)
private def box22705_8_gram2_run96 : Option (Grid 12) := box22705_8_gram2_run96Rows.map Grid.ofRows
private theorem box22705_8_gram2_run96_eq : (box22705_8_gram2_run64.bind (run row22705Orientation.signs 29 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086ba)) = box22705_8_gram2_run96 := by decide +kernel

private theorem box22705_8_gram2_run : box22705_8_gram1_left.bind (run row22705Orientation.signs 125 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8b296a095b974985397539143a0439043954192a064904390a940a6408430b4a8a095809398539143a04390438451405195416490439054a34093914390435431) = box22705_8_gram2_run96 :=
  run_from_eq row22705Orientation.signs 32 93 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8b296a095b974985397539143a0439043954192a064904390a940a6408430b4a8a095809398539143a04390438451405195416490439054a34093914390435431 box22705_8_gram2_run0_eq (run_from_eq row22705Orientation.signs 32 61 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8 box22705_8_gram2_run32_eq (run_from_eq row22705Orientation.signs 32 29 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086ba box22705_8_gram2_run64_eq (box22705_8_gram2_run96_eq)))

private def box22705_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram2_run96 0 0 4 8 (-143805930803929) false).map Grid.toRows)
private def box22705_8_gram2_left : Option (Grid 12) := box22705_8_gram2_leftRows.map Grid.ofRows
private theorem box22705_8_gram2_left_eq : splitChild? row22705Orientation.signs box22705_8_gram2_run96 0 0 4 8 (-143805930803929) false = box22705_8_gram2_left := by decide +kernel

private def box22705_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram2_run96 0 0 4 8 (-143805930803929) true).map Grid.toRows)
private def box22705_8_gram2_right : Option (Grid 12) := box22705_8_gram2_rightRows.map Grid.ofRows
private theorem box22705_8_gram2_right_eq : splitChild? row22705Orientation.signs box22705_8_gram2_run96 0 0 4 8 (-143805930803929) true = box22705_8_gram2_right := by decide +kernel

private def box22705_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram2_left.bind (run row22705Orientation.signs 12 0x84a68694a6408430a6b86498809686948094a09398408430))).map Grid.toRows)
private def box22705_8_gram3_run0 : Option (Grid 12) := box22705_8_gram3_run0Rows.map Grid.ofRows
private theorem box22705_8_gram3_run0_eq : (box22705_8_gram2_left.bind (run row22705Orientation.signs 12 0x84a68694a6408430a6b86498809686948094a09398408430)) = box22705_8_gram3_run0 := by decide +kernel

private theorem box22705_8_gram3_run : box22705_8_gram2_left.bind (run row22705Orientation.signs 12 0x84a68694a6408430a6b86498809686948094a09398408430) = box22705_8_gram3_run0 :=
  box22705_8_gram3_run0_eq

def box22705_8_gram3 : Tree 12 := .close 12 0x84a68694a6408430a6b86498809686948094a09398408430
private theorem box22705_8_gram3_checked : box22705_8_gram3.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box22705_8_gram3_run (by decide +kernel)

private def box22705_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram2_right.bind (run row22705Orientation.signs 12 0xb460642042b760b4b264b043405164b0b7a8b4a85487a784))).map Grid.toRows)
private def box22705_8_gram4_run0 : Option (Grid 12) := box22705_8_gram4_run0Rows.map Grid.ofRows
private theorem box22705_8_gram4_run0_eq : (box22705_8_gram2_right.bind (run row22705Orientation.signs 12 0xb460642042b760b4b264b043405164b0b7a8b4a85487a784)) = box22705_8_gram4_run0 := by decide +kernel

private theorem box22705_8_gram4_run : box22705_8_gram2_right.bind (run row22705Orientation.signs 12 0xb460642042b760b4b264b043405164b0b7a8b4a85487a784) = box22705_8_gram4_run0 :=
  box22705_8_gram4_run0_eq

def box22705_8_gram4 : Tree 12 := .close 12 0xb460642042b760b4b264b043405164b0b7a8b4a85487a784
private theorem box22705_8_gram4_checked : box22705_8_gram4.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box22705_8_gram4_run (by decide +kernel)

def box22705_8_gram2 : Tree 12 := .split 125 0x86baa6b8a3b880969860a640b34086baa6b8b4a8b064a093b083a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b0839840a640b340843086baa6b8a3b8b4a88096b064a093b083b340843086baa6b8a3b8b4a88096b064b0839853b340843086baa6b8b4a88096b064b08364904390a640843086baa6b8b4a88096a095a0439043b3a29541a940a640843086baa6b8a095b264809364904390a940a64086bab4a8b296a095b974985397539143a0439043954192a064904390a940a6408430b4a8a095809398539143a04390438451405195416490439054a34093914390435431 4 8 (-143805930803929) box22705_8_gram3 box22705_8_gram4
private theorem box22705_8_gram2_checked : box22705_8_gram2.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box22705_8_gram2_run box22705_8_gram2_left_eq box22705_8_gram2_right_eq box22705_8_gram3_checked box22705_8_gram4_checked

private def box22705_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram1_right.bind (run row22705Orientation.signs 1 0x8043))).map Grid.toRows)
private def box22705_8_gram5_run0 : Option (Grid 12) := box22705_8_gram5_run0Rows.map Grid.ofRows
private theorem box22705_8_gram5_run0_eq : (box22705_8_gram1_right.bind (run row22705Orientation.signs 1 0x8043)) = box22705_8_gram5_run0 := by decide +kernel

private theorem box22705_8_gram5_run : box22705_8_gram1_right.bind (run row22705Orientation.signs 1 0x8043) = box22705_8_gram5_run0 :=
  box22705_8_gram5_run0_eq

def box22705_8_gram5 : Tree 12 := .close 1 0x8043
private theorem box22705_8_gram5_checked : box22705_8_gram5.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box22705_8_gram5_run (by decide +kernel)

def box22705_8_gram1 : Tree 12 := .split 16 0xa051a25332102153321042877532a132827121303210a2532153321021303210 3 4 (88430061072652) box22705_8_gram2 box22705_8_gram5
private theorem box22705_8_gram1_checked : box22705_8_gram1.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22705_8_gram1_run box22705_8_gram1_left_eq box22705_8_gram1_right_eq box22705_8_gram2_checked box22705_8_gram5_checked

private def box22705_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram0_right.bind (run row22705Orientation.signs 31 0x43a2a253321021533210428782537532213032102153213032102153a051954121303210b3a5a175b58454a321534351213032105487a784215321303210))).map Grid.toRows)
private def box22705_8_gram6_run0 : Option (Grid 12) := box22705_8_gram6_run0Rows.map Grid.ofRows
private theorem box22705_8_gram6_run0_eq : (box22705_8_gram0_right.bind (run row22705Orientation.signs 31 0x43a2a253321021533210428782537532213032102153213032102153a051954121303210b3a5a175b58454a321534351213032105487a784215321303210)) = box22705_8_gram6_run0 := by decide +kernel

private theorem box22705_8_gram6_run : box22705_8_gram0_right.bind (run row22705Orientation.signs 31 0x43a2a253321021533210428782537532213032102153213032102153a051954121303210b3a5a175b58454a321534351213032105487a784215321303210) = box22705_8_gram6_run0 :=
  box22705_8_gram6_run0_eq

private def box22705_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram6_run0 0 0 3 4 (114604252531892) false).map Grid.toRows)
private def box22705_8_gram6_left : Option (Grid 12) := box22705_8_gram6_leftRows.map Grid.ofRows
private theorem box22705_8_gram6_left_eq : splitChild? row22705Orientation.signs box22705_8_gram6_run0 0 0 3 4 (114604252531892) false = box22705_8_gram6_left := by decide +kernel

private def box22705_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram6_run0 0 0 3 4 (114604252531892) true).map Grid.toRows)
private def box22705_8_gram6_right : Option (Grid 12) := box22705_8_gram6_rightRows.map Grid.ofRows
private theorem box22705_8_gram6_right_eq : splitChild? row22705Orientation.signs box22705_8_gram6_run0 0 0 3 4 (114604252531892) true = box22705_8_gram6_right := by decide +kernel

private def box22705_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram6_left.bind (run row22705Orientation.signs 6 0xa175a7846490847540515431))).map Grid.toRows)
private def box22705_8_gram7_run0 : Option (Grid 12) := box22705_8_gram7_run0Rows.map Grid.ofRows
private theorem box22705_8_gram7_run0_eq : (box22705_8_gram6_left.bind (run row22705Orientation.signs 6 0xa175a7846490847540515431)) = box22705_8_gram7_run0 := by decide +kernel

private theorem box22705_8_gram7_run : box22705_8_gram6_left.bind (run row22705Orientation.signs 6 0xa175a7846490847540515431) = box22705_8_gram7_run0 :=
  box22705_8_gram7_run0_eq

private def box22705_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram7_run0 0 0 3 4 (86132205756884) false).map Grid.toRows)
private def box22705_8_gram7_left : Option (Grid 12) := box22705_8_gram7_leftRows.map Grid.ofRows
private theorem box22705_8_gram7_left_eq : splitChild? row22705Orientation.signs box22705_8_gram7_run0 0 0 3 4 (86132205756884) false = box22705_8_gram7_left := by decide +kernel

private def box22705_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram7_run0 0 0 3 4 (86132205756884) true).map Grid.toRows)
private def box22705_8_gram7_right : Option (Grid 12) := box22705_8_gram7_rightRows.map Grid.ofRows
private theorem box22705_8_gram7_right_eq : splitChild? row22705Orientation.signs box22705_8_gram7_run0 0 0 3 4 (86132205756884) true = box22705_8_gram7_right := by decide +kernel

private def box22705_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram7_left.bind (run row22705Orientation.signs 32 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4a784b264b06482534253b043a7514051954150316490a940a640b340b2403210b7a8b4a8847571a4b064a754a154a05421539143b043a0439043405153415431))).map Grid.toRows)
private def box22705_8_gram8_run0 : Option (Grid 12) := box22705_8_gram8_run0Rows.map Grid.ofRows
private theorem box22705_8_gram8_run0_eq : (box22705_8_gram7_left.bind (run row22705Orientation.signs 32 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4a784b264b06482534253b043a7514051954150316490a940a640b340b2403210b7a8b4a8847571a4b064a754a154a05421539143b043a0439043405153415431)) = box22705_8_gram8_run0 := by decide +kernel

private def box22705_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram8_run0.bind (run row22705Orientation.signs 32 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4))).map Grid.toRows)
private def box22705_8_gram8_run32 : Option (Grid 12) := box22705_8_gram8_run32Rows.map Grid.ofRows
private theorem box22705_8_gram8_run32_eq : (box22705_8_gram8_run0.bind (run row22705Orientation.signs 32 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4)) = box22705_8_gram8_run32 := by decide +kernel

private def box22705_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram8_run32.bind (run row22705Orientation.signs 9 0x321032b821b7b296829671a498638253a743))).map Grid.toRows)
private def box22705_8_gram8_run64 : Option (Grid 12) := box22705_8_gram8_run64Rows.map Grid.ofRows
private theorem box22705_8_gram8_run64_eq : (box22705_8_gram8_run32.bind (run row22705Orientation.signs 9 0x321032b821b7b296829671a498638253a743)) = box22705_8_gram8_run64 := by decide +kernel

private theorem box22705_8_gram8_run : box22705_8_gram7_left.bind (run row22705Orientation.signs 73 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4a784b264b06482534253b043a7514051954150316490a940a640b340b2403210b7a8b4a8847571a4b064a754a154a05421539143b043a0439043405153415431) = box22705_8_gram8_run64 :=
  run_from_eq row22705Orientation.signs 32 41 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4a784b264b06482534253b043a7514051954150316490a940a640b340b2403210b7a8b4a8847571a4b064a754a154a05421539143b043a0439043405153415431 box22705_8_gram8_run0_eq (run_from_eq row22705Orientation.signs 32 9 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4 box22705_8_gram8_run32_eq (box22705_8_gram8_run64_eq))

def box22705_8_gram8 : Tree 12 := .close 73 0x321032b821b7b296829671a498638253a74373b26342b73292403240213086baa6b8b7a842b74287b296a17586b463b4b19382537532a75164b0b960b940a640b3409240324086bab7a842b74287a09571a4a784b264b06482534253b043a7514051954150316490a940a640b340b2403210b7a8b4a8847571a4b064a754a154a05421539143b043a0439043405153415431
private theorem box22705_8_gram8_checked : box22705_8_gram8.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22705_8_gram8_run (by decide +kernel)

private def box22705_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram7_right.bind (run row22705Orientation.signs 25 0x42a3b083b340a3b8b083b340b083b340b083b340b083b340b083b340b083b340b064b0836490b340b24080b4b064b0434031))).map Grid.toRows)
private def box22705_8_gram9_run0 : Option (Grid 12) := box22705_8_gram9_run0Rows.map Grid.ofRows
private theorem box22705_8_gram9_run0_eq : (box22705_8_gram7_right.bind (run row22705Orientation.signs 25 0x42a3b083b340a3b8b083b340b083b340b083b340b083b340b083b340b083b340b064b0836490b340b24080b4b064b0434031)) = box22705_8_gram9_run0 := by decide +kernel

private theorem box22705_8_gram9_run : box22705_8_gram7_right.bind (run row22705Orientation.signs 25 0x42a3b083b340a3b8b083b340b083b340b083b340b083b340b083b340b083b340b064b0836490b340b24080b4b064b0434031) = box22705_8_gram9_run0 :=
  box22705_8_gram9_run0_eq

private def box22705_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram9_run0 0 0 4 8 (-92425592932798) false).map Grid.toRows)
private def box22705_8_gram9_left : Option (Grid 12) := box22705_8_gram9_leftRows.map Grid.ofRows
private theorem box22705_8_gram9_left_eq : splitChild? row22705Orientation.signs box22705_8_gram9_run0 0 0 4 8 (-92425592932798) false = box22705_8_gram9_left := by decide +kernel

private def box22705_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22705Orientation.signs box22705_8_gram9_run0 0 0 4 8 (-92425592932798) true).map Grid.toRows)
private def box22705_8_gram9_right : Option (Grid 12) := box22705_8_gram9_rightRows.map Grid.ofRows
private theorem box22705_8_gram9_right_eq : splitChild? row22705Orientation.signs box22705_8_gram9_run0 0 0 4 8 (-92425592932798) true = box22705_8_gram9_right := by decide +kernel

private def box22705_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram9_left.bind (run row22705Orientation.signs 29 0xb460642042b7b29660b4b08360726490b960b940b340924042b7428776b470b460b4b264b064b0838253537164b0b340b7a8b4a871a4a784a184))).map Grid.toRows)
private def box22705_8_gram10_run0 : Option (Grid 12) := box22705_8_gram10_run0Rows.map Grid.ofRows
private theorem box22705_8_gram10_run0_eq : (box22705_8_gram9_left.bind (run row22705Orientation.signs 29 0xb460642042b7b29660b4b08360726490b960b940b340924042b7428776b470b460b4b264b064b0838253537164b0b340b7a8b4a871a4a784a184)) = box22705_8_gram10_run0 := by decide +kernel

private theorem box22705_8_gram10_run : box22705_8_gram9_left.bind (run row22705Orientation.signs 29 0xb460642042b7b29660b4b08360726490b960b940b340924042b7428776b470b460b4b264b064b0838253537164b0b340b7a8b4a871a4a784a184) = box22705_8_gram10_run0 :=
  box22705_8_gram10_run0_eq

def box22705_8_gram10 : Tree 12 := .close 29 0xb460642042b7b29660b4b08360726490b960b940b340924042b7428776b470b460b4b264b064b0838253537164b0b340b7a8b4a871a4a784a184
private theorem box22705_8_gram10_checked : box22705_8_gram10.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box22705_8_gram10_run (by decide +kernel)

private def box22705_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784))).map Grid.toRows)
private def box22705_8_gram11_run0 : Option (Grid 12) := box22705_8_gram11_run0Rows.map Grid.ofRows
private theorem box22705_8_gram11_run0_eq : (box22705_8_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784)) = box22705_8_gram11_run0 := by decide +kernel

private theorem box22705_8_gram11_run : box22705_8_gram9_right.bind (run row22705Orientation.signs 2 0xa075a784) = box22705_8_gram11_run0 :=
  box22705_8_gram11_run0_eq

def box22705_8_gram11 : Tree 12 := .close 2 0xa075a784
private theorem box22705_8_gram11_checked : box22705_8_gram11.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box22705_8_gram11_run (by decide +kernel)

def box22705_8_gram9 : Tree 12 := .split 25 0x42a3b083b340a3b8b083b340b083b340b083b340b083b340b083b340b083b340b064b0836490b340b24080b4b064b0434031 4 8 (-92425592932798) box22705_8_gram10 box22705_8_gram11
private theorem box22705_8_gram9_checked : box22705_8_gram9.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box22705_8_gram9_run box22705_8_gram9_left_eq box22705_8_gram9_right_eq box22705_8_gram10_checked box22705_8_gram11_checked

def box22705_8_gram7 : Tree 12 := .split 6 0xa175a7846490847540515431 3 4 (86132205756884) box22705_8_gram8 box22705_8_gram9
private theorem box22705_8_gram7_checked : box22705_8_gram7.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box22705_8_gram7_run box22705_8_gram7_left_eq box22705_8_gram7_right_eq box22705_8_gram8_checked box22705_8_gram9_checked

private def box22705_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram6_right.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974a67454a3a193a7539753a253215395439143b043a0437532537173514351a051534140316490a640924043b88475a17571a4a754a15454a342a3a74354314031))).map Grid.toRows)
private def box22705_8_gram12_run0 : Option (Grid 12) := box22705_8_gram12_run0Rows.map Grid.ofRows
private theorem box22705_8_gram12_run0_eq : (box22705_8_gram6_right.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974a67454a3a193a7539753a253215395439143b043a0437532537173514351a051534140316490a640924043b88475a17571a4a754a15454a342a3a74354314031)) = box22705_8_gram12_run0 := by decide +kernel

private def box22705_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram12_run0.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974))).map Grid.toRows)
private def box22705_8_gram12_run32 : Option (Grid 12) := box22705_8_gram12_run32Rows.map Grid.ofRows
private theorem box22705_8_gram12_run32_eq : (box22705_8_gram12_run0.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974)) = box22705_8_gram12_run32 := by decide +kernel

private def box22705_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram12_run32.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4))).map Grid.toRows)
private def box22705_8_gram12_run64 : Option (Grid 12) := box22705_8_gram12_run64Rows.map Grid.ofRows
private theorem box22705_8_gram12_run64_eq : (box22705_8_gram12_run32.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4)) = box22705_8_gram12_run64 := by decide +kernel

private def box22705_8_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram12_run64.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083))).map Grid.toRows)
private def box22705_8_gram12_run96 : Option (Grid 12) := box22705_8_gram12_run96Rows.map Grid.ofRows
private theorem box22705_8_gram12_run96_eq : (box22705_8_gram12_run64.bind (run row22705Orientation.signs 32 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083)) = box22705_8_gram12_run96 := by decide +kernel

private def box22705_8_gram12_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22705_8_gram12_run96.bind (run row22705Orientation.signs 13 0x80438462423164902130321086ba82baa6b842b7b296a2758253))).map Grid.toRows)
private def box22705_8_gram12_run128 : Option (Grid 12) := box22705_8_gram12_run128Rows.map Grid.ofRows
private theorem box22705_8_gram12_run128_eq : (box22705_8_gram12_run96.bind (run row22705Orientation.signs 13 0x80438462423164902130321086ba82baa6b842b7b296a2758253)) = box22705_8_gram12_run128 := by decide +kernel

private theorem box22705_8_gram12_run : box22705_8_gram6_right.bind (run row22705Orientation.signs 141 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974a67454a3a193a7539753a253215395439143b043a0437532537173514351a051534140316490a640924043b88475a17571a4a754a15454a342a3a74354314031) = box22705_8_gram12_run128 :=
  run_from_eq row22705Orientation.signs 32 109 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974a67454a3a193a7539753a253215395439143b043a0437532537173514351a051534140316490a640924043b88475a17571a4a754a15454a342a3a74354314031 box22705_8_gram12_run0_eq (run_from_eq row22705Orientation.signs 32 77 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974 box22705_8_gram12_run32_eq (run_from_eq row22705Orientation.signs 32 45 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4 box22705_8_gram12_run64_eq (run_from_eq row22705Orientation.signs 32 13 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083 box22705_8_gram12_run96_eq (box22705_8_gram12_run128_eq))))

def box22705_8_gram12 : Tree 12 := .close 141 0x80438462423164902130321086ba82baa6b842b7b296a27582532153a743605286427532537153414231503164b06490b940a64092402130321086ba82baa6b8a3b8b7a8b4a842b77385847586b471a4b264b06454a3a193b083b273a25382532153a7439143b3a26052a342a732537173514351a05153414231503140316490a940a640654021303210b7a8b4a842b773858475a17580b471a4b264b06454a3a193a2532153a74391436052a732537173514351a05153414231503140316490a94065402130321086bab7a8b4a8b29673858475a17571a4b974a67454a3a193a7539753a253215395439143b043a0437532537173514351a051534140316490a640924043b88475a17571a4a754a15454a342a3a74354314031
private theorem box22705_8_gram12_checked : box22705_8_gram12.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box22705_8_gram12_run (by decide +kernel)

def box22705_8_gram6 : Tree 12 := .split 31 0x43a2a253321021533210428782537532213032102153213032102153a051954121303210b3a5a175b58454a321534351213032105487a784215321303210 3 4 (114604252531892) box22705_8_gram7 box22705_8_gram12
private theorem box22705_8_gram6_checked : box22705_8_gram6.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22705_8_gram6_run box22705_8_gram6_left_eq box22705_8_gram6_right_eq box22705_8_gram7_checked box22705_8_gram12_checked

def box22705_8_gram0 : Tree 12 := .split 22 0x738521535371503121303210738595a3215332105371502164902130321064a9738521855371827173514390 4 8 (-119920735672641) box22705_8_gram1 box22705_8_gram6
private theorem box22705_8_gram0_checked : box22705_8_gram0.checkToFrom row22705Orientation.signs (fun _ => false) box22705_8_start = true :=
  Tree.checkToFrom_split_eq box22705_8_gram0_run box22705_8_gram0_left_eq box22705_8_gram0_right_eq box22705_8_gram1_checked box22705_8_gram6_checked

def box22705_8 : CoherenceTree 12 := .box box22705_8_gram0

theorem box22705_8_checked : box22705_8.withAngles row22705Pattern row22705Orientation.signs row22705Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22705Pattern) (s := row22705Orientation.signs) (cuts := row22705Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22705_8_gram0)
    box22705_8_start_eq box22705_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
