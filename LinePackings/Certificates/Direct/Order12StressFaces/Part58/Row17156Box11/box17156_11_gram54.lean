module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11.Bounds

/-! # Gram checks for row 17156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_11_gram54_run : box17156_11_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram0_right

private def box17156_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram0_right 0 0 1 2 (81316881852646) false).map Grid.toRows)
private def box17156_11_gram54_left : Option (Grid 12) := box17156_11_gram54_leftRows.map Grid.ofRows
private theorem box17156_11_gram54_left_eq : splitChild? row17156Orientation.signs box17156_11_gram0_right 0 0 1 2 (81316881852646) false = box17156_11_gram54_left := by decide +kernel

private def box17156_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram0_right 0 0 1 2 (81316881852646) true).map Grid.toRows)
private def box17156_11_gram54_right : Option (Grid 12) := box17156_11_gram54_rightRows.map Grid.ofRows
private theorem box17156_11_gram54_right_eq : splitChild? row17156Orientation.signs box17156_11_gram0_right 0 0 1 2 (81316881852646) true = box17156_11_gram54_right := by decide +kernel

private def box17156_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram54_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_11_gram55_run0 : Option (Grid 12) := box17156_11_gram55_run0Rows.map Grid.ofRows
private theorem box17156_11_gram55_run0_eq : (box17156_11_gram54_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_11_gram55_run0 := by decide +kernel

private theorem box17156_11_gram55_run : box17156_11_gram54_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_11_gram55_run0 :=
  box17156_11_gram55_run0_eq

private def box17156_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram55_run0 0 0 1 6 (-74273345197499) false).map Grid.toRows)
private def box17156_11_gram55_left : Option (Grid 12) := box17156_11_gram55_leftRows.map Grid.ofRows
private theorem box17156_11_gram55_left_eq : splitChild? row17156Orientation.signs box17156_11_gram55_run0 0 0 1 6 (-74273345197499) false = box17156_11_gram55_left := by decide +kernel

private def box17156_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram55_run0 0 0 1 6 (-74273345197499) true).map Grid.toRows)
private def box17156_11_gram55_right : Option (Grid 12) := box17156_11_gram55_rightRows.map Grid.ofRows
private theorem box17156_11_gram55_right_eq : splitChild? row17156Orientation.signs box17156_11_gram55_run0 0 0 1 6 (-74273345197499) true = box17156_11_gram55_right := by decide +kernel

private theorem box17156_11_gram56_run : box17156_11_gram55_left.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram55_left :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram55_left

private def box17156_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram55_left 0 0 1 2 (53406426128872) false).map Grid.toRows)
private def box17156_11_gram56_left : Option (Grid 12) := box17156_11_gram56_leftRows.map Grid.ofRows
private theorem box17156_11_gram56_left_eq : splitChild? row17156Orientation.signs box17156_11_gram55_left 0 0 1 2 (53406426128872) false = box17156_11_gram56_left := by decide +kernel

private def box17156_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram55_left 0 0 1 2 (53406426128872) true).map Grid.toRows)
private def box17156_11_gram56_right : Option (Grid 12) := box17156_11_gram56_rightRows.map Grid.ofRows
private theorem box17156_11_gram56_right_eq : splitChild? row17156Orientation.signs box17156_11_gram55_left 0 0 1 2 (53406426128872) true = box17156_11_gram56_right := by decide +kernel

private def box17156_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram56_left.bind (run row17156Orientation.signs 22 0x6031631063416031432132616341432132616341432132616341432132616341432132616310634143213210))).map Grid.toRows)
private def box17156_11_gram57_run0 : Option (Grid 12) := box17156_11_gram57_run0Rows.map Grid.ofRows
private theorem box17156_11_gram57_run0_eq : (box17156_11_gram56_left.bind (run row17156Orientation.signs 22 0x6031631063416031432132616341432132616341432132616341432132616341432132616310634143213210)) = box17156_11_gram57_run0 := by decide +kernel

private theorem box17156_11_gram57_run : box17156_11_gram56_left.bind (run row17156Orientation.signs 22 0x6031631063416031432132616341432132616341432132616341432132616341432132616310634143213210) = box17156_11_gram57_run0 :=
  box17156_11_gram57_run0_eq

private def box17156_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram57_run0 0 0 1 6 (-96597973334867) false).map Grid.toRows)
private def box17156_11_gram57_left : Option (Grid 12) := box17156_11_gram57_leftRows.map Grid.ofRows
private theorem box17156_11_gram57_left_eq : splitChild? row17156Orientation.signs box17156_11_gram57_run0 0 0 1 6 (-96597973334867) false = box17156_11_gram57_left := by decide +kernel

private def box17156_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram57_run0 0 0 1 6 (-96597973334867) true).map Grid.toRows)
private def box17156_11_gram57_right : Option (Grid 12) := box17156_11_gram57_rightRows.map Grid.ofRows
private theorem box17156_11_gram57_right_eq : splitChild? row17156Orientation.signs box17156_11_gram57_run0 0 0 1 6 (-96597973334867) true = box17156_11_gram57_right := by decide +kernel

private def box17156_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram57_left.bind (run row17156Orientation.signs 13 0x6431632132404320326140616341603140314321436132616310))).map Grid.toRows)
private def box17156_11_gram58_run0 : Option (Grid 12) := box17156_11_gram58_run0Rows.map Grid.ofRows
private theorem box17156_11_gram58_run0_eq : (box17156_11_gram57_left.bind (run row17156Orientation.signs 13 0x6431632132404320326140616341603140314321436132616310)) = box17156_11_gram58_run0 := by decide +kernel

private theorem box17156_11_gram58_run : box17156_11_gram57_left.bind (run row17156Orientation.signs 13 0x6431632132404320326140616341603140314321436132616310) = box17156_11_gram58_run0 :=
  box17156_11_gram58_run0_eq

def box17156_11_gram58 : Tree 12 := .close 13 0x6431632132404320326140616341603140314321436132616310
private theorem box17156_11_gram58_checked : box17156_11_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram58_run (by decide +kernel)

private def box17156_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram57_right.bind (run row17156Orientation.signs 1 0x3160))).map Grid.toRows)
private def box17156_11_gram59_run0 : Option (Grid 12) := box17156_11_gram59_run0Rows.map Grid.ofRows
private theorem box17156_11_gram59_run0_eq : (box17156_11_gram57_right.bind (run row17156Orientation.signs 1 0x3160)) = box17156_11_gram59_run0 := by decide +kernel

private theorem box17156_11_gram59_run : box17156_11_gram57_right.bind (run row17156Orientation.signs 1 0x3160) = box17156_11_gram59_run0 :=
  box17156_11_gram59_run0_eq

def box17156_11_gram59 : Tree 12 := .close 1 0x3160
private theorem box17156_11_gram59_checked : box17156_11_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram59_run (by decide +kernel)

def box17156_11_gram57 : Tree 12 := .split 22 0x6031631063416031432132616341432132616341432132616341432132616341432132616310634143213210 1 6 (-96597973334867) box17156_11_gram58 box17156_11_gram59
private theorem box17156_11_gram57_checked : box17156_11_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram57_run box17156_11_gram57_left_eq box17156_11_gram57_right_eq box17156_11_gram58_checked box17156_11_gram59_checked

private def box17156_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram56_right.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_11_gram60_run0 : Option (Grid 12) := box17156_11_gram60_run0Rows.map Grid.ofRows
private theorem box17156_11_gram60_run0_eq : (box17156_11_gram56_right.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_11_gram60_run0 := by decide +kernel

private theorem box17156_11_gram60_run : box17156_11_gram56_right.bind (run row17156Orientation.signs 2 0x43213210) = box17156_11_gram60_run0 :=
  box17156_11_gram60_run0_eq

private def box17156_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram60_run0 0 0 1 6 (-96597973334867) false).map Grid.toRows)
private def box17156_11_gram60_left : Option (Grid 12) := box17156_11_gram60_leftRows.map Grid.ofRows
private theorem box17156_11_gram60_left_eq : splitChild? row17156Orientation.signs box17156_11_gram60_run0 0 0 1 6 (-96597973334867) false = box17156_11_gram60_left := by decide +kernel

private def box17156_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram60_run0 0 0 1 6 (-96597973334867) true).map Grid.toRows)
private def box17156_11_gram60_right : Option (Grid 12) := box17156_11_gram60_rightRows.map Grid.ofRows
private theorem box17156_11_gram60_right_eq : splitChild? row17156Orientation.signs box17156_11_gram60_run0 0 0 1 6 (-96597973334867) true = box17156_11_gram60_right := by decide +kernel

private def box17156_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram60_left.bind (run row17156Orientation.signs 2 0xa6416310))).map Grid.toRows)
private def box17156_11_gram61_run0 : Option (Grid 12) := box17156_11_gram61_run0Rows.map Grid.ofRows
private theorem box17156_11_gram61_run0_eq : (box17156_11_gram60_left.bind (run row17156Orientation.signs 2 0xa6416310)) = box17156_11_gram61_run0 := by decide +kernel

private theorem box17156_11_gram61_run : box17156_11_gram60_left.bind (run row17156Orientation.signs 2 0xa6416310) = box17156_11_gram61_run0 :=
  box17156_11_gram61_run0_eq

private def box17156_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram61_run0 0 0 1 2 (67361653990759) false).map Grid.toRows)
private def box17156_11_gram61_left : Option (Grid 12) := box17156_11_gram61_leftRows.map Grid.ofRows
private theorem box17156_11_gram61_left_eq : splitChild? row17156Orientation.signs box17156_11_gram61_run0 0 0 1 2 (67361653990759) false = box17156_11_gram61_left := by decide +kernel

private def box17156_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram61_run0 0 0 1 2 (67361653990759) true).map Grid.toRows)
private def box17156_11_gram61_right : Option (Grid 12) := box17156_11_gram61_rightRows.map Grid.ofRows
private theorem box17156_11_gram61_right_eq : splitChild? row17156Orientation.signs box17156_11_gram61_run0 0 0 1 2 (67361653990759) true = box17156_11_gram61_right := by decide +kernel

private def box17156_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram61_left.bind (run row17156Orientation.signs 6 0x631060316321326163414321))).map Grid.toRows)
private def box17156_11_gram62_run0 : Option (Grid 12) := box17156_11_gram62_run0Rows.map Grid.ofRows
private theorem box17156_11_gram62_run0_eq : (box17156_11_gram61_left.bind (run row17156Orientation.signs 6 0x631060316321326163414321)) = box17156_11_gram62_run0 := by decide +kernel

private theorem box17156_11_gram62_run : box17156_11_gram61_left.bind (run row17156Orientation.signs 6 0x631060316321326163414321) = box17156_11_gram62_run0 :=
  box17156_11_gram62_run0_eq

def box17156_11_gram62 : Tree 12 := .close 6 0x631060316321326163414321
private theorem box17156_11_gram62_checked : box17156_11_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram62_run (by decide +kernel)

private def box17156_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram61_right.bind (run row17156Orientation.signs 32 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5b2a4a164a67282a18571a271ba61a1647164827387a1a671742174207120a6727032a2767164736274327364b243736251427432513263414321402173203210))).map Grid.toRows)
private def box17156_11_gram63_run0 : Option (Grid 12) := box17156_11_gram63_run0Rows.map Grid.ofRows
private theorem box17156_11_gram63_run0_eq : (box17156_11_gram61_right.bind (run row17156Orientation.signs 32 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5b2a4a164a67282a18571a271ba61a1647164827387a1a671742174207120a6727032a2767164736274327364b243736251427432513263414321402173203210)) = box17156_11_gram63_run0 := by decide +kernel

private def box17156_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram63_run0.bind (run row17156Orientation.signs 32 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5))).map Grid.toRows)
private def box17156_11_gram63_run32 : Option (Grid 12) := box17156_11_gram63_run32Rows.map Grid.ofRows
private theorem box17156_11_gram63_run32_eq : (box17156_11_gram63_run0.bind (run row17156Orientation.signs 32 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5)) = box17156_11_gram63_run32 := by decide +kernel

private def box17156_11_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram63_run32.bind (run row17156Orientation.signs 17 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a8))).map Grid.toRows)
private def box17156_11_gram63_run64 : Option (Grid 12) := box17156_11_gram63_run64Rows.map Grid.ofRows
private theorem box17156_11_gram63_run64_eq : (box17156_11_gram63_run32.bind (run row17156Orientation.signs 17 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a8)) = box17156_11_gram63_run64 := by decide +kernel

private theorem box17156_11_gram63_run : box17156_11_gram61_right.bind (run row17156Orientation.signs 81 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5b2a4a164a67282a18571a271ba61a1647164827387a1a671742174207120a6727032a2767164736274327364b243736251427432513263414321402173203210) = box17156_11_gram63_run64 :=
  run_from_eq row17156Orientation.signs 32 49 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5b2a4a164a67282a18571a271ba61a1647164827387a1a671742174207120a6727032a2767164736274327364b243736251427432513263414321402173203210 box17156_11_gram63_run0_eq (run_from_eq row17156Orientation.signs 32 17 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5 box17156_11_gram63_run32_eq (box17156_11_gram63_run64_eq))

def box17156_11_gram63 : Tree 12 := .close 81 0x51a4a16454b353a243a251a2a382a67254325132a281a271a521a3215321a5b8b3a853a7518782b5b2a4ba84a164716484a253a2a3827382a6728432813287a182a1a271a52185217421a5b882b5a1b47164b132813282a185217421a321b1a682b5b2a4a164a67282a18571a271ba61a1647164827387a1a671742174207120a6727032a2767164736274327364b243736251427432513263414321402173203210
private theorem box17156_11_gram63_checked : box17156_11_gram63.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram63_run (by decide +kernel)

def box17156_11_gram61 : Tree 12 := .split 2 0xa6416310 1 2 (67361653990759) box17156_11_gram62 box17156_11_gram63
private theorem box17156_11_gram61_checked : box17156_11_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram61_run box17156_11_gram61_left_eq box17156_11_gram61_right_eq box17156_11_gram62_checked box17156_11_gram63_checked

private def box17156_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram60_right.bind (run row17156Orientation.signs 3 0x326163416310))).map Grid.toRows)
private def box17156_11_gram64_run0 : Option (Grid 12) := box17156_11_gram64_run0Rows.map Grid.ofRows
private theorem box17156_11_gram64_run0_eq : (box17156_11_gram60_right.bind (run row17156Orientation.signs 3 0x326163416310)) = box17156_11_gram64_run0 := by decide +kernel

private theorem box17156_11_gram64_run : box17156_11_gram60_right.bind (run row17156Orientation.signs 3 0x326163416310) = box17156_11_gram64_run0 :=
  box17156_11_gram64_run0_eq

def box17156_11_gram64 : Tree 12 := .close 3 0x326163416310
private theorem box17156_11_gram64_checked : box17156_11_gram64.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram64_run (by decide +kernel)

def box17156_11_gram60 : Tree 12 := .split 2 0x43213210 1 6 (-96597973334867) box17156_11_gram61 box17156_11_gram64
private theorem box17156_11_gram60_checked : box17156_11_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram60_run box17156_11_gram60_left_eq box17156_11_gram60_right_eq box17156_11_gram61_checked box17156_11_gram64_checked

def box17156_11_gram56 : Tree 12 := .split 0 0x0 1 2 (53406426128872) box17156_11_gram57 box17156_11_gram60
private theorem box17156_11_gram56_checked : box17156_11_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram56_run box17156_11_gram56_left_eq box17156_11_gram56_right_eq box17156_11_gram57_checked box17156_11_gram60_checked

private def box17156_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram55_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_11_gram65_run0 : Option (Grid 12) := box17156_11_gram65_run0Rows.map Grid.ofRows
private theorem box17156_11_gram65_run0_eq : (box17156_11_gram55_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_11_gram65_run0 := by decide +kernel

private theorem box17156_11_gram65_run : box17156_11_gram55_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_11_gram65_run0 :=
  box17156_11_gram65_run0_eq

def box17156_11_gram65 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_11_gram65_checked : box17156_11_gram65.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram65_run (by decide +kernel)

def box17156_11_gram55 : Tree 12 := .split 2 0x43104021 1 6 (-74273345197499) box17156_11_gram56 box17156_11_gram65
private theorem box17156_11_gram55_checked : box17156_11_gram55.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram55_run box17156_11_gram55_left_eq box17156_11_gram55_right_eq box17156_11_gram56_checked box17156_11_gram65_checked

private def box17156_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram54_right.bind (run row17156Orientation.signs 11 0x43212130321021303210213032102130321051422130))).map Grid.toRows)
private def box17156_11_gram66_run0 : Option (Grid 12) := box17156_11_gram66_run0Rows.map Grid.ofRows
private theorem box17156_11_gram66_run0_eq : (box17156_11_gram54_right.bind (run row17156Orientation.signs 11 0x43212130321021303210213032102130321051422130)) = box17156_11_gram66_run0 := by decide +kernel

private theorem box17156_11_gram66_run : box17156_11_gram54_right.bind (run row17156Orientation.signs 11 0x43212130321021303210213032102130321051422130) = box17156_11_gram66_run0 :=
  box17156_11_gram66_run0_eq

private def box17156_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram66_run0 0 0 1 6 (-74273345197499) false).map Grid.toRows)
private def box17156_11_gram66_left : Option (Grid 12) := box17156_11_gram66_leftRows.map Grid.ofRows
private theorem box17156_11_gram66_left_eq : splitChild? row17156Orientation.signs box17156_11_gram66_run0 0 0 1 6 (-74273345197499) false = box17156_11_gram66_left := by decide +kernel

private def box17156_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram66_run0 0 0 1 6 (-74273345197499) true).map Grid.toRows)
private def box17156_11_gram66_right : Option (Grid 12) := box17156_11_gram66_rightRows.map Grid.ofRows
private theorem box17156_11_gram66_right_eq : splitChild? row17156Orientation.signs box17156_11_gram66_run0 0 0 1 6 (-74273345197499) true = box17156_11_gram66_right := by decide +kernel

private theorem box17156_11_gram67_run : box17156_11_gram66_left.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram66_left :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram66_left

private def box17156_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram66_left 0 0 1 6 (-96597973334867) false).map Grid.toRows)
private def box17156_11_gram67_left : Option (Grid 12) := box17156_11_gram67_leftRows.map Grid.ofRows
private theorem box17156_11_gram67_left_eq : splitChild? row17156Orientation.signs box17156_11_gram66_left 0 0 1 6 (-96597973334867) false = box17156_11_gram67_left := by decide +kernel

private def box17156_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram66_left 0 0 1 6 (-96597973334867) true).map Grid.toRows)
private def box17156_11_gram67_right : Option (Grid 12) := box17156_11_gram67_rightRows.map Grid.ofRows
private theorem box17156_11_gram67_right_eq : splitChild? row17156Orientation.signs box17156_11_gram66_left 0 0 1 6 (-96597973334867) true = box17156_11_gram67_right := by decide +kernel

private def box17156_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram67_left.bind (run row17156Orientation.signs 2 0xa276a641))).map Grid.toRows)
private def box17156_11_gram68_run0 : Option (Grid 12) := box17156_11_gram68_run0Rows.map Grid.ofRows
private theorem box17156_11_gram68_run0_eq : (box17156_11_gram67_left.bind (run row17156Orientation.signs 2 0xa276a641)) = box17156_11_gram68_run0 := by decide +kernel

private theorem box17156_11_gram68_run : box17156_11_gram67_left.bind (run row17156Orientation.signs 2 0xa276a641) = box17156_11_gram68_run0 :=
  box17156_11_gram68_run0_eq

private def box17156_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram68_run0 0 0 1 2 (93833888156223) false).map Grid.toRows)
private def box17156_11_gram68_left : Option (Grid 12) := box17156_11_gram68_leftRows.map Grid.ofRows
private theorem box17156_11_gram68_left_eq : splitChild? row17156Orientation.signs box17156_11_gram68_run0 0 0 1 2 (93833888156223) false = box17156_11_gram68_left := by decide +kernel

private def box17156_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram68_run0 0 0 1 2 (93833888156223) true).map Grid.toRows)
private def box17156_11_gram68_right : Option (Grid 12) := box17156_11_gram68_rightRows.map Grid.ofRows
private theorem box17156_11_gram68_right_eq : splitChild? row17156Orientation.signs box17156_11_gram68_run0 0 0 1 2 (93833888156223) true = box17156_11_gram68_right := by decide +kernel

private def box17156_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram68_left.bind (run row17156Orientation.signs 32 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5b2a4a16471647432703282a1a6718571a271ba61732173207120a16471647064743287a1a6717321712071647064b243a6727432513282314321402173203210))).map Grid.toRows)
private def box17156_11_gram69_run0 : Option (Grid 12) := box17156_11_gram69_run0Rows.map Grid.ofRows
private theorem box17156_11_gram69_run0_eq : (box17156_11_gram68_left.bind (run row17156Orientation.signs 32 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5b2a4a16471647432703282a1a6718571a271ba61732173207120a16471647064743287a1a6717321712071647064b243a6727432513282314321402173203210)) = box17156_11_gram69_run0 := by decide +kernel

private def box17156_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram69_run0.bind (run row17156Orientation.signs 32 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5))).map Grid.toRows)
private def box17156_11_gram69_run32 : Option (Grid 12) := box17156_11_gram69_run32Rows.map Grid.ofRows
private theorem box17156_11_gram69_run32_eq : (box17156_11_gram69_run0.bind (run row17156Orientation.signs 32 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5)) = box17156_11_gram69_run32 := by decide +kernel

private def box17156_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram69_run32.bind (run row17156Orientation.signs 5 0x51a7518771a551a28132))).map Grid.toRows)
private def box17156_11_gram69_run64 : Option (Grid 12) := box17156_11_gram69_run64Rows.map Grid.ofRows
private theorem box17156_11_gram69_run64_eq : (box17156_11_gram69_run32.bind (run row17156Orientation.signs 5 0x51a7518771a551a28132)) = box17156_11_gram69_run64 := by decide +kernel

private theorem box17156_11_gram69_run : box17156_11_gram68_left.bind (run row17156Orientation.signs 69 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5b2a4a16471647432703282a1a6718571a271ba61732173207120a16471647064743287a1a6717321712071647064b243a6727432513282314321402173203210) = box17156_11_gram69_run64 :=
  run_from_eq row17156Orientation.signs 32 37 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5b2a4a16471647432703282a1a6718571a271ba61732173207120a16471647064743287a1a6717321712071647064b243a6727432513282314321402173203210 box17156_11_gram69_run0_eq (run_from_eq row17156Orientation.signs 32 5 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5 box17156_11_gram69_run32_eq (box17156_11_gram69_run64_eq))

def box17156_11_gram69 : Tree 12 := .close 69 0x51a7518771a551a281325132a5b853a2a382a271a5218521a321a5b8518782b5b2a4a164813287a182a1a671a271852182b5b2a4a16471647432813282a1a671a27185217321712082b5b2a4a16471647432703282a1a6718571a271ba61732173207120a16471647064743287a1a6717321712071647064b243a6727432513282314321402173203210
private theorem box17156_11_gram69_checked : box17156_11_gram69.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram69_run (by decide +kernel)

private def box17156_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram68_right.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210a16471649143a572863274325132703287a182a1a671a2717321432194602130732063207120321071647064a6727432a0418231432140212130732042103210))).map Grid.toRows)
private def box17156_11_gram70_run0 : Option (Grid 12) := box17156_11_gram70_run0Rows.map Grid.ofRows
private theorem box17156_11_gram70_run0_eq : (box17156_11_gram68_right.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210a16471649143a572863274325132703287a182a1a671a2717321432194602130732063207120321071647064a6727432a0418231432140212130732042103210)) = box17156_11_gram70_run0 := by decide +kernel

private def box17156_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram70_run0.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210))).map Grid.toRows)
private def box17156_11_gram70_run32 : Option (Grid 12) := box17156_11_gram70_run32Rows.map Grid.ofRows
private theorem box17156_11_gram70_run32_eq : (box17156_11_gram70_run0.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210)) = box17156_11_gram70_run32 := by decide +kernel

private def box17156_11_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram70_run32.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a961))).map Grid.toRows)
private def box17156_11_gram70_run64 : Option (Grid 12) := box17156_11_gram70_run64Rows.map Grid.ofRows
private theorem box17156_11_gram70_run64_eq : (box17156_11_gram70_run32.bind (run row17156Orientation.signs 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a961)) = box17156_11_gram70_run64 := by decide +kernel

private theorem box17156_11_gram70_run : box17156_11_gram68_right.bind (run row17156Orientation.signs 96 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210a16471649143a572863274325132703287a182a1a671a2717321432194602130732063207120321071647064a6727432a0418231432140212130732042103210) = box17156_11_gram70_run64 :=
  run_from_eq row17156Orientation.signs 32 64 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210a16471649143a572863274325132703287a182a1a671a2717321432194602130732063207120321071647064a6727432a0418231432140212130732042103210 box17156_11_gram70_run0_eq (run_from_eq row17156Orientation.signs 32 32 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210 box17156_11_gram70_run32_eq (box17156_11_gram70_run64_eq))

def box17156_11_gram70 : Tree 12 := .close 96 0xb6a363a2a382a672a271718682b5a295869392839863b26387a186a192302130321063b9a5b8b3a882b5b975b7a4b2a4813282a1a97198718571a271ba61a9617461a321b960b1a6b0a682b5b2a4a164a0648693a9839163b24363726072b042513287a19871a671a5718571a271ba61a32173214321a0217021213071203210a16471649143a572863274325132703287a182a1a671a2717321432194602130732063207120321071647064a6727432a0418231432140212130732042103210
private theorem box17156_11_gram70_checked : box17156_11_gram70.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram70_run (by decide +kernel)

def box17156_11_gram68 : Tree 12 := .split 2 0xa276a641 1 2 (93833888156223) box17156_11_gram69 box17156_11_gram70
private theorem box17156_11_gram68_checked : box17156_11_gram68.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram68_run box17156_11_gram68_left_eq box17156_11_gram68_right_eq box17156_11_gram69_checked box17156_11_gram70_checked

private def box17156_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram67_right.bind (run row17156Orientation.signs 18 0x10b8b1a4a164b1a6a671ba617120b1a671647064a67274324031a27673624361a6416310))).map Grid.toRows)
private def box17156_11_gram71_run0 : Option (Grid 12) := box17156_11_gram71_run0Rows.map Grid.ofRows
private theorem box17156_11_gram71_run0_eq : (box17156_11_gram67_right.bind (run row17156Orientation.signs 18 0x10b8b1a4a164b1a6a671ba617120b1a671647064a67274324031a27673624361a6416310)) = box17156_11_gram71_run0 := by decide +kernel

private theorem box17156_11_gram71_run : box17156_11_gram67_right.bind (run row17156Orientation.signs 18 0x10b8b1a4a164b1a6a671ba617120b1a671647064a67274324031a27673624361a6416310) = box17156_11_gram71_run0 :=
  box17156_11_gram71_run0_eq

def box17156_11_gram71 : Tree 12 := .close 18 0x10b8b1a4a164b1a6a671ba617120b1a671647064a67274324031a27673624361a6416310
private theorem box17156_11_gram71_checked : box17156_11_gram71.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram71_run (by decide +kernel)

def box17156_11_gram67 : Tree 12 := .split 0 0x0 1 6 (-96597973334867) box17156_11_gram68 box17156_11_gram71
private theorem box17156_11_gram67_checked : box17156_11_gram67.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram67_run box17156_11_gram67_left_eq box17156_11_gram67_right_eq box17156_11_gram68_checked box17156_11_gram71_checked

private def box17156_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram66_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_11_gram72_run0 : Option (Grid 12) := box17156_11_gram72_run0Rows.map Grid.ofRows
private theorem box17156_11_gram72_run0_eq : (box17156_11_gram66_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_11_gram72_run0 := by decide +kernel

private theorem box17156_11_gram72_run : box17156_11_gram66_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_11_gram72_run0 :=
  box17156_11_gram72_run0_eq

def box17156_11_gram72 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_11_gram72_checked : box17156_11_gram72.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram72_run (by decide +kernel)

def box17156_11_gram66 : Tree 12 := .split 11 0x43212130321021303210213032102130321051422130 1 6 (-74273345197499) box17156_11_gram67 box17156_11_gram72
private theorem box17156_11_gram66_checked : box17156_11_gram66.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram66_run box17156_11_gram66_left_eq box17156_11_gram66_right_eq box17156_11_gram67_checked box17156_11_gram72_checked

def box17156_11_gram54 : Tree 12 := .split 0 0x0 1 2 (81316881852646) box17156_11_gram55 box17156_11_gram66
theorem box17156_11_gram54_checked : box17156_11_gram54.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram54_run box17156_11_gram54_left_eq box17156_11_gram54_right_eq box17156_11_gram55_checked box17156_11_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
