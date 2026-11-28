module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box13.Bounds

/-! # Gram checks for row 17156 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_13_gram56_run : box17156_13_gram0_right.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram0_right :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram0_right

private def box17156_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram0_right 0 0 1 2 (82138144704290) false).map Grid.toRows)
private def box17156_13_gram56_left : Option (Grid 12) := box17156_13_gram56_leftRows.map Grid.ofRows
private theorem box17156_13_gram56_left_eq : splitChild? row17156Orientation.signs box17156_13_gram0_right 0 0 1 2 (82138144704290) false = box17156_13_gram56_left := by decide +kernel

private def box17156_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram0_right 0 0 1 2 (82138144704290) true).map Grid.toRows)
private def box17156_13_gram56_right : Option (Grid 12) := box17156_13_gram56_rightRows.map Grid.ofRows
private theorem box17156_13_gram56_right_eq : splitChild? row17156Orientation.signs box17156_13_gram0_right 0 0 1 2 (82138144704290) true = box17156_13_gram56_right := by decide +kernel

private def box17156_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram56_left.bind (run row17156Orientation.signs 2 0x43104021))).map Grid.toRows)
private def box17156_13_gram57_run0 : Option (Grid 12) := box17156_13_gram57_run0Rows.map Grid.ofRows
private theorem box17156_13_gram57_run0_eq : (box17156_13_gram56_left.bind (run row17156Orientation.signs 2 0x43104021)) = box17156_13_gram57_run0 := by decide +kernel

private theorem box17156_13_gram57_run : box17156_13_gram56_left.bind (run row17156Orientation.signs 2 0x43104021) = box17156_13_gram57_run0 :=
  box17156_13_gram57_run0_eq

private def box17156_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram57_run0 0 0 1 6 (-76002818065445) false).map Grid.toRows)
private def box17156_13_gram57_left : Option (Grid 12) := box17156_13_gram57_leftRows.map Grid.ofRows
private theorem box17156_13_gram57_left_eq : splitChild? row17156Orientation.signs box17156_13_gram57_run0 0 0 1 6 (-76002818065445) false = box17156_13_gram57_left := by decide +kernel

private def box17156_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram57_run0 0 0 1 6 (-76002818065445) true).map Grid.toRows)
private def box17156_13_gram57_right : Option (Grid 12) := box17156_13_gram57_rightRows.map Grid.ofRows
private theorem box17156_13_gram57_right_eq : splitChild? row17156Orientation.signs box17156_13_gram57_run0 0 0 1 6 (-76002818065445) true = box17156_13_gram57_right := by decide +kernel

private def box17156_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram57_left.bind (run row17156Orientation.signs 1 0xa641))).map Grid.toRows)
private def box17156_13_gram58_run0 : Option (Grid 12) := box17156_13_gram58_run0Rows.map Grid.ofRows
private theorem box17156_13_gram58_run0_eq : (box17156_13_gram57_left.bind (run row17156Orientation.signs 1 0xa641)) = box17156_13_gram58_run0 := by decide +kernel

private theorem box17156_13_gram58_run : box17156_13_gram57_left.bind (run row17156Orientation.signs 1 0xa641) = box17156_13_gram58_run0 :=
  box17156_13_gram58_run0_eq

private def box17156_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram58_run0 0 0 1 2 (54910218403309) false).map Grid.toRows)
private def box17156_13_gram58_left : Option (Grid 12) := box17156_13_gram58_leftRows.map Grid.ofRows
private theorem box17156_13_gram58_left_eq : splitChild? row17156Orientation.signs box17156_13_gram58_run0 0 0 1 2 (54910218403309) false = box17156_13_gram58_left := by decide +kernel

private def box17156_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram58_run0 0 0 1 2 (54910218403309) true).map Grid.toRows)
private def box17156_13_gram58_right : Option (Grid 12) := box17156_13_gram58_rightRows.map Grid.ofRows
private theorem box17156_13_gram58_right_eq : splitChild? row17156Orientation.signs box17156_13_gram58_run0 0 0 1 2 (54910218403309) true = box17156_13_gram58_right := by decide +kernel

private def box17156_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram58_left.bind (run row17156Orientation.signs 19 0xa672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276634143213210))).map Grid.toRows)
private def box17156_13_gram59_run0 : Option (Grid 12) := box17156_13_gram59_run0Rows.map Grid.ofRows
private theorem box17156_13_gram59_run0_eq : (box17156_13_gram58_left.bind (run row17156Orientation.signs 19 0xa672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276634143213210)) = box17156_13_gram59_run0 := by decide +kernel

private theorem box17156_13_gram59_run : box17156_13_gram58_left.bind (run row17156Orientation.signs 19 0xa672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276634143213210) = box17156_13_gram59_run0 :=
  box17156_13_gram59_run0_eq

private def box17156_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram59_run0 0 0 1 6 (-98162346027133) false).map Grid.toRows)
private def box17156_13_gram59_left : Option (Grid 12) := box17156_13_gram59_leftRows.map Grid.ofRows
private theorem box17156_13_gram59_left_eq : splitChild? row17156Orientation.signs box17156_13_gram59_run0 0 0 1 6 (-98162346027133) false = box17156_13_gram59_left := by decide +kernel

private def box17156_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram59_run0 0 0 1 6 (-98162346027133) true).map Grid.toRows)
private def box17156_13_gram59_right : Option (Grid 12) := box17156_13_gram59_rightRows.map Grid.ofRows
private theorem box17156_13_gram59_right_eq : splitChild? row17156Orientation.signs box17156_13_gram59_run0 0 0 1 6 (-98162346027133) true = box17156_13_gram59_right := by decide +kernel

private def box17156_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram59_left.bind (run row17156Orientation.signs 14 0x32616341432132616341432132616341432132616310716460316310))).map Grid.toRows)
private def box17156_13_gram60_run0 : Option (Grid 12) := box17156_13_gram60_run0Rows.map Grid.ofRows
private theorem box17156_13_gram60_run0_eq : (box17156_13_gram59_left.bind (run row17156Orientation.signs 14 0x32616341432132616341432132616341432132616310716460316310)) = box17156_13_gram60_run0 := by decide +kernel

private theorem box17156_13_gram60_run : box17156_13_gram59_left.bind (run row17156Orientation.signs 14 0x32616341432132616341432132616341432132616310716460316310) = box17156_13_gram60_run0 :=
  box17156_13_gram60_run0_eq

private def box17156_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram60_run0 0 0 1 2 (41296255252818) false).map Grid.toRows)
private def box17156_13_gram60_left : Option (Grid 12) := box17156_13_gram60_leftRows.map Grid.ofRows
private theorem box17156_13_gram60_left_eq : splitChild? row17156Orientation.signs box17156_13_gram60_run0 0 0 1 2 (41296255252818) false = box17156_13_gram60_left := by decide +kernel

private def box17156_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram60_run0 0 0 1 2 (41296255252818) true).map Grid.toRows)
private def box17156_13_gram60_right : Option (Grid 12) := box17156_13_gram60_rightRows.map Grid.ofRows
private theorem box17156_13_gram60_right_eq : splitChild? row17156Orientation.signs box17156_13_gram60_run0 0 0 1 2 (41296255252818) true = box17156_13_gram60_right := by decide +kernel

private def box17156_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram60_left.bind (run row17156Orientation.signs 10 0x3172736271627352613232616341632143213210))).map Grid.toRows)
private def box17156_13_gram61_run0 : Option (Grid 12) := box17156_13_gram61_run0Rows.map Grid.ofRows
private theorem box17156_13_gram61_run0_eq : (box17156_13_gram60_left.bind (run row17156Orientation.signs 10 0x3172736271627352613232616341632143213210)) = box17156_13_gram61_run0 := by decide +kernel

private theorem box17156_13_gram61_run : box17156_13_gram60_left.bind (run row17156Orientation.signs 10 0x3172736271627352613232616341632143213210) = box17156_13_gram61_run0 :=
  box17156_13_gram61_run0_eq

def box17156_13_gram61 : Tree 12 := .close 10 0x3172736271627352613232616341632143213210
private theorem box17156_13_gram61_checked : box17156_13_gram61.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram60_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram61_run (by decide +kernel)

private def box17156_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram60_right.bind (run row17156Orientation.signs 2 0x63213210))).map Grid.toRows)
private def box17156_13_gram62_run0 : Option (Grid 12) := box17156_13_gram62_run0Rows.map Grid.ofRows
private theorem box17156_13_gram62_run0_eq : (box17156_13_gram60_right.bind (run row17156Orientation.signs 2 0x63213210)) = box17156_13_gram62_run0 := by decide +kernel

private theorem box17156_13_gram62_run : box17156_13_gram60_right.bind (run row17156Orientation.signs 2 0x63213210) = box17156_13_gram62_run0 :=
  box17156_13_gram62_run0_eq

def box17156_13_gram62 : Tree 12 := .close 2 0x63213210
private theorem box17156_13_gram62_checked : box17156_13_gram62.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram62_run (by decide +kernel)

def box17156_13_gram60 : Tree 12 := .split 14 0x32616341432132616341432132616341432132616310716460316310 1 2 (41296255252818) box17156_13_gram61 box17156_13_gram62
private theorem box17156_13_gram60_checked : box17156_13_gram60.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram60_run box17156_13_gram60_left_eq box17156_13_gram60_right_eq box17156_13_gram61_checked box17156_13_gram62_checked

private def box17156_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram59_right.bind (run row17156Orientation.signs 8 0xa162a632a26132616341a621a3216310))).map Grid.toRows)
private def box17156_13_gram63_run0 : Option (Grid 12) := box17156_13_gram63_run0Rows.map Grid.ofRows
private theorem box17156_13_gram63_run0_eq : (box17156_13_gram59_right.bind (run row17156Orientation.signs 8 0xa162a632a26132616341a621a3216310)) = box17156_13_gram63_run0 := by decide +kernel

private theorem box17156_13_gram63_run : box17156_13_gram59_right.bind (run row17156Orientation.signs 8 0xa162a632a26132616341a621a3216310) = box17156_13_gram63_run0 :=
  box17156_13_gram63_run0_eq

def box17156_13_gram63 : Tree 12 := .close 8 0xa162a632a26132616341a621a3216310
private theorem box17156_13_gram63_checked : box17156_13_gram63.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram63_run (by decide +kernel)

def box17156_13_gram59 : Tree 12 := .split 19 0xa672a276a672a276a672a276a672a276a672a276a672a276a672a276a672a276634143213210 1 6 (-98162346027133) box17156_13_gram60 box17156_13_gram63
private theorem box17156_13_gram59_checked : box17156_13_gram59.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram59_run box17156_13_gram59_left_eq box17156_13_gram59_right_eq box17156_13_gram60_checked box17156_13_gram63_checked

private def box17156_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram58_right.bind (run row17156Orientation.signs 2 0x43213210))).map Grid.toRows)
private def box17156_13_gram64_run0 : Option (Grid 12) := box17156_13_gram64_run0Rows.map Grid.ofRows
private theorem box17156_13_gram64_run0_eq : (box17156_13_gram58_right.bind (run row17156Orientation.signs 2 0x43213210)) = box17156_13_gram64_run0 := by decide +kernel

private theorem box17156_13_gram64_run : box17156_13_gram58_right.bind (run row17156Orientation.signs 2 0x43213210) = box17156_13_gram64_run0 :=
  box17156_13_gram64_run0_eq

private def box17156_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram64_run0 0 0 1 6 (-98162346027133) false).map Grid.toRows)
private def box17156_13_gram64_left : Option (Grid 12) := box17156_13_gram64_leftRows.map Grid.ofRows
private theorem box17156_13_gram64_left_eq : splitChild? row17156Orientation.signs box17156_13_gram64_run0 0 0 1 6 (-98162346027133) false = box17156_13_gram64_left := by decide +kernel

private def box17156_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram64_run0 0 0 1 6 (-98162346027133) true).map Grid.toRows)
private def box17156_13_gram64_right : Option (Grid 12) := box17156_13_gram64_rightRows.map Grid.ofRows
private theorem box17156_13_gram64_right_eq : splitChild? row17156Orientation.signs box17156_13_gram64_run0 0 0 1 6 (-98162346027133) true = box17156_13_gram64_right := by decide +kernel

private def box17156_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram64_left.bind (run row17156Orientation.signs 2 0x73626310))).map Grid.toRows)
private def box17156_13_gram65_run0 : Option (Grid 12) := box17156_13_gram65_run0Rows.map Grid.ofRows
private theorem box17156_13_gram65_run0_eq : (box17156_13_gram64_left.bind (run row17156Orientation.signs 2 0x73626310)) = box17156_13_gram65_run0 := by decide +kernel

private theorem box17156_13_gram65_run : box17156_13_gram64_left.bind (run row17156Orientation.signs 2 0x73626310) = box17156_13_gram65_run0 :=
  box17156_13_gram65_run0_eq

private def box17156_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram65_run0 0 0 1 2 (68524181553799) false).map Grid.toRows)
private def box17156_13_gram65_left : Option (Grid 12) := box17156_13_gram65_leftRows.map Grid.ofRows
private theorem box17156_13_gram65_left_eq : splitChild? row17156Orientation.signs box17156_13_gram65_run0 0 0 1 2 (68524181553799) false = box17156_13_gram65_left := by decide +kernel

private def box17156_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram65_run0 0 0 1 2 (68524181553799) true).map Grid.toRows)
private def box17156_13_gram65_right : Option (Grid 12) := box17156_13_gram65_rightRows.map Grid.ofRows
private theorem box17156_13_gram65_right_eq : splitChild? row17156Orientation.signs box17156_13_gram65_run0 0 0 1 2 (68524181553799) true = box17156_13_gram65_right := by decide +kernel

private def box17156_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram65_left.bind (run row17156Orientation.signs 32 0xa0868693a0638063a672a07270629832803286a182a1a26192316031a621a3216321631086a7a16482739163a67263726172607287a1a2717321702171207162706270326031716473627432736473627432634143213210))).map Grid.toRows)
private def box17156_13_gram66_run0 : Option (Grid 12) := box17156_13_gram66_run0Rows.map Grid.ofRows
private theorem box17156_13_gram66_run0_eq : (box17156_13_gram65_left.bind (run row17156Orientation.signs 32 0xa0868693a0638063a672a07270629832803286a182a1a26192316031a621a3216321631086a7a16482739163a67263726172607287a1a2717321702171207162706270326031716473627432736473627432634143213210)) = box17156_13_gram66_run0 := by decide +kernel

private def box17156_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram66_run0.bind (run row17156Orientation.signs 12 0xa0868693a0638063a672a07270629832803286a182a1a261))).map Grid.toRows)
private def box17156_13_gram66_run32 : Option (Grid 12) := box17156_13_gram66_run32Rows.map Grid.ofRows
private theorem box17156_13_gram66_run32_eq : (box17156_13_gram66_run0.bind (run row17156Orientation.signs 12 0xa0868693a0638063a672a07270629832803286a182a1a261)) = box17156_13_gram66_run32 := by decide +kernel

private theorem box17156_13_gram66_run : box17156_13_gram65_left.bind (run row17156Orientation.signs 44 0xa0868693a0638063a672a07270629832803286a182a1a26192316031a621a3216321631086a7a16482739163a67263726172607287a1a2717321702171207162706270326031716473627432736473627432634143213210) = box17156_13_gram66_run32 :=
  run_from_eq row17156Orientation.signs 32 12 0xa0868693a0638063a672a07270629832803286a182a1a26192316031a621a3216321631086a7a16482739163a67263726172607287a1a2717321702171207162706270326031716473627432736473627432634143213210 box17156_13_gram66_run0_eq (box17156_13_gram66_run32_eq)

def box17156_13_gram66 : Tree 12 := .close 44 0xa0868693a0638063a672a07270629832803286a182a1a26192316031a621a3216321631086a7a16482739163a67263726172607287a1a2717321702171207162706270326031716473627432736473627432634143213210
private theorem box17156_13_gram66_checked : box17156_13_gram66.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram66_run (by decide +kernel)

private def box17156_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram65_right.bind (run row17156Orientation.signs 3 0x634143213210))).map Grid.toRows)
private def box17156_13_gram67_run0 : Option (Grid 12) := box17156_13_gram67_run0Rows.map Grid.ofRows
private theorem box17156_13_gram67_run0_eq : (box17156_13_gram65_right.bind (run row17156Orientation.signs 3 0x634143213210)) = box17156_13_gram67_run0 := by decide +kernel

private theorem box17156_13_gram67_run : box17156_13_gram65_right.bind (run row17156Orientation.signs 3 0x634143213210) = box17156_13_gram67_run0 :=
  box17156_13_gram67_run0_eq

private def box17156_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram67_run0 0 0 1 6 (-109242110007977) false).map Grid.toRows)
private def box17156_13_gram67_left : Option (Grid 12) := box17156_13_gram67_leftRows.map Grid.ofRows
private theorem box17156_13_gram67_left_eq : splitChild? row17156Orientation.signs box17156_13_gram67_run0 0 0 1 6 (-109242110007977) false = box17156_13_gram67_left := by decide +kernel

private def box17156_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram67_run0 0 0 1 6 (-109242110007977) true).map Grid.toRows)
private def box17156_13_gram67_right : Option (Grid 12) := box17156_13_gram67_rightRows.map Grid.ofRows
private theorem box17156_13_gram67_right_eq : splitChild? row17156Orientation.signs box17156_13_gram67_run0 0 0 1 6 (-109242110007977) true = box17156_13_gram67_right := by decide +kernel

private def box17156_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram67_left.bind (run row17156Orientation.signs 3 0xa276a6416031))).map Grid.toRows)
private def box17156_13_gram68_run0 : Option (Grid 12) := box17156_13_gram68_run0Rows.map Grid.ofRows
private theorem box17156_13_gram68_run0_eq : (box17156_13_gram67_left.bind (run row17156Orientation.signs 3 0xa276a6416031)) = box17156_13_gram68_run0 := by decide +kernel

private theorem box17156_13_gram68_run : box17156_13_gram67_left.bind (run row17156Orientation.signs 3 0xa276a6416031) = box17156_13_gram68_run0 :=
  box17156_13_gram68_run0_eq

private def box17156_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram68_run0 0 0 1 2 (75331163129044) false).map Grid.toRows)
private def box17156_13_gram68_left : Option (Grid 12) := box17156_13_gram68_leftRows.map Grid.ofRows
private theorem box17156_13_gram68_left_eq : splitChild? row17156Orientation.signs box17156_13_gram68_run0 0 0 1 2 (75331163129044) false = box17156_13_gram68_left := by decide +kernel

private def box17156_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram68_run0 0 0 1 2 (75331163129044) true).map Grid.toRows)
private def box17156_13_gram68_right : Option (Grid 12) := box17156_13_gram68_rightRows.map Grid.ofRows
private theorem box17156_13_gram68_right_eq : splitChild? row17156Orientation.signs box17156_13_gram68_run0 0 0 1 2 (75331163129044) true = box17156_13_gram68_right := by decide +kernel

private def box17156_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram68_left.bind (run row17156Orientation.signs 24 0x32a882b5b2a4a3428571a271ba61716287a1a671712071647064b243a672746251427432513242614321402173203210))).map Grid.toRows)
private def box17156_13_gram69_run0 : Option (Grid 12) := box17156_13_gram69_run0Rows.map Grid.ofRows
private theorem box17156_13_gram69_run0_eq : (box17156_13_gram68_left.bind (run row17156Orientation.signs 24 0x32a882b5b2a4a3428571a271ba61716287a1a671712071647064b243a672746251427432513242614321402173203210)) = box17156_13_gram69_run0 := by decide +kernel

private theorem box17156_13_gram69_run : box17156_13_gram68_left.bind (run row17156Orientation.signs 24 0x32a882b5b2a4a3428571a271ba61716287a1a671712071647064b243a672746251427432513242614321402173203210) = box17156_13_gram69_run0 :=
  box17156_13_gram69_run0_eq

def box17156_13_gram69 : Tree 12 := .close 24 0x32a882b5b2a4a3428571a271ba61716287a1a671712071647064b243a672746251427432513242614321402173203210
private theorem box17156_13_gram69_checked : box17156_13_gram69.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram69_run (by decide +kernel)

private def box17156_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram68_right.bind (run row17156Orientation.signs 32 0x62a7a28382a1a641a32182b5a1b4b2a4a164a672b1328571a271ba617120b1a6b2a4a1647164a672703287a1a271ba61742173217120736471647064b243a6725142743251324321402173203210))).map Grid.toRows)
private def box17156_13_gram70_run0 : Option (Grid 12) := box17156_13_gram70_run0Rows.map Grid.ofRows
private theorem box17156_13_gram70_run0_eq : (box17156_13_gram68_right.bind (run row17156Orientation.signs 32 0x62a7a28382a1a641a32182b5a1b4b2a4a164a672b1328571a271ba617120b1a6b2a4a1647164a672703287a1a271ba61742173217120736471647064b243a6725142743251324321402173203210)) = box17156_13_gram70_run0 := by decide +kernel

private def box17156_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram70_run0.bind (run row17156Orientation.signs 7 0x62a7a28382a1a641a32182b5a1b4))).map Grid.toRows)
private def box17156_13_gram70_run32 : Option (Grid 12) := box17156_13_gram70_run32Rows.map Grid.ofRows
private theorem box17156_13_gram70_run32_eq : (box17156_13_gram70_run0.bind (run row17156Orientation.signs 7 0x62a7a28382a1a641a32182b5a1b4)) = box17156_13_gram70_run32 := by decide +kernel

private theorem box17156_13_gram70_run : box17156_13_gram68_right.bind (run row17156Orientation.signs 39 0x62a7a28382a1a641a32182b5a1b4b2a4a164a672b1328571a271ba617120b1a6b2a4a1647164a672703287a1a271ba61742173217120736471647064b243a6725142743251324321402173203210) = box17156_13_gram70_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x62a7a28382a1a641a32182b5a1b4b2a4a164a672b1328571a271ba617120b1a6b2a4a1647164a672703287a1a271ba61742173217120736471647064b243a6725142743251324321402173203210 box17156_13_gram70_run0_eq (box17156_13_gram70_run32_eq)

def box17156_13_gram70 : Tree 12 := .close 39 0x62a7a28382a1a641a32182b5a1b4b2a4a164a672b1328571a271ba617120b1a6b2a4a1647164a672703287a1a271ba61742173217120736471647064b243a6725142743251324321402173203210
private theorem box17156_13_gram70_checked : box17156_13_gram70.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram70_run (by decide +kernel)

def box17156_13_gram68 : Tree 12 := .split 3 0xa276a6416031 1 2 (75331163129044) box17156_13_gram69 box17156_13_gram70
private theorem box17156_13_gram68_checked : box17156_13_gram68.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram68_run box17156_13_gram68_left_eq box17156_13_gram68_right_eq box17156_13_gram69_checked box17156_13_gram70_checked

private def box17156_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram67_right.bind (run row17156Orientation.signs 5 0x60316321326163416310))).map Grid.toRows)
private def box17156_13_gram71_run0 : Option (Grid 12) := box17156_13_gram71_run0Rows.map Grid.ofRows
private theorem box17156_13_gram71_run0_eq : (box17156_13_gram67_right.bind (run row17156Orientation.signs 5 0x60316321326163416310)) = box17156_13_gram71_run0 := by decide +kernel

private theorem box17156_13_gram71_run : box17156_13_gram67_right.bind (run row17156Orientation.signs 5 0x60316321326163416310) = box17156_13_gram71_run0 :=
  box17156_13_gram71_run0_eq

def box17156_13_gram71 : Tree 12 := .close 5 0x60316321326163416310
private theorem box17156_13_gram71_checked : box17156_13_gram71.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram71_run (by decide +kernel)

def box17156_13_gram67 : Tree 12 := .split 3 0x634143213210 1 6 (-109242110007977) box17156_13_gram68 box17156_13_gram71
private theorem box17156_13_gram67_checked : box17156_13_gram67.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram67_run box17156_13_gram67_left_eq box17156_13_gram67_right_eq box17156_13_gram68_checked box17156_13_gram71_checked

def box17156_13_gram65 : Tree 12 := .split 2 0x73626310 1 2 (68524181553799) box17156_13_gram66 box17156_13_gram67
private theorem box17156_13_gram65_checked : box17156_13_gram65.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram65_run box17156_13_gram65_left_eq box17156_13_gram65_right_eq box17156_13_gram66_checked box17156_13_gram67_checked

private def box17156_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram64_right.bind (run row17156Orientation.signs 5 0x61323261634163216310))).map Grid.toRows)
private def box17156_13_gram72_run0 : Option (Grid 12) := box17156_13_gram72_run0Rows.map Grid.ofRows
private theorem box17156_13_gram72_run0_eq : (box17156_13_gram64_right.bind (run row17156Orientation.signs 5 0x61323261634163216310)) = box17156_13_gram72_run0 := by decide +kernel

private theorem box17156_13_gram72_run : box17156_13_gram64_right.bind (run row17156Orientation.signs 5 0x61323261634163216310) = box17156_13_gram72_run0 :=
  box17156_13_gram72_run0_eq

def box17156_13_gram72 : Tree 12 := .close 5 0x61323261634163216310
private theorem box17156_13_gram72_checked : box17156_13_gram72.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram72_run (by decide +kernel)

def box17156_13_gram64 : Tree 12 := .split 2 0x43213210 1 6 (-98162346027133) box17156_13_gram65 box17156_13_gram72
private theorem box17156_13_gram64_checked : box17156_13_gram64.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram64_run box17156_13_gram64_left_eq box17156_13_gram64_right_eq box17156_13_gram65_checked box17156_13_gram72_checked

def box17156_13_gram58 : Tree 12 := .split 1 0xa641 1 2 (54910218403309) box17156_13_gram59 box17156_13_gram64
private theorem box17156_13_gram58_checked : box17156_13_gram58.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram58_run box17156_13_gram58_left_eq box17156_13_gram58_right_eq box17156_13_gram59_checked box17156_13_gram64_checked

private def box17156_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram57_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_13_gram73_run0 : Option (Grid 12) := box17156_13_gram73_run0Rows.map Grid.ofRows
private theorem box17156_13_gram73_run0_eq : (box17156_13_gram57_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_13_gram73_run0 := by decide +kernel

private theorem box17156_13_gram73_run : box17156_13_gram57_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_13_gram73_run0 :=
  box17156_13_gram73_run0_eq

def box17156_13_gram73 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_13_gram73_checked : box17156_13_gram73.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram73_run (by decide +kernel)

def box17156_13_gram57 : Tree 12 := .split 2 0x43104021 1 6 (-76002818065445) box17156_13_gram58 box17156_13_gram73
private theorem box17156_13_gram57_checked : box17156_13_gram57.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram57_run box17156_13_gram57_left_eq box17156_13_gram57_right_eq box17156_13_gram58_checked box17156_13_gram73_checked

private def box17156_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram56_right.bind (run row17156Orientation.signs 5 0x21303210514221303210))).map Grid.toRows)
private def box17156_13_gram74_run0 : Option (Grid 12) := box17156_13_gram74_run0Rows.map Grid.ofRows
private theorem box17156_13_gram74_run0_eq : (box17156_13_gram56_right.bind (run row17156Orientation.signs 5 0x21303210514221303210)) = box17156_13_gram74_run0 := by decide +kernel

private theorem box17156_13_gram74_run : box17156_13_gram56_right.bind (run row17156Orientation.signs 5 0x21303210514221303210) = box17156_13_gram74_run0 :=
  box17156_13_gram74_run0_eq

private def box17156_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram74_run0 0 0 1 6 (-76002818065445) false).map Grid.toRows)
private def box17156_13_gram74_left : Option (Grid 12) := box17156_13_gram74_leftRows.map Grid.ofRows
private theorem box17156_13_gram74_left_eq : splitChild? row17156Orientation.signs box17156_13_gram74_run0 0 0 1 6 (-76002818065445) false = box17156_13_gram74_left := by decide +kernel

private def box17156_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram74_run0 0 0 1 6 (-76002818065445) true).map Grid.toRows)
private def box17156_13_gram74_right : Option (Grid 12) := box17156_13_gram74_rightRows.map Grid.ofRows
private theorem box17156_13_gram74_right_eq : splitChild? row17156Orientation.signs box17156_13_gram74_run0 0 0 1 6 (-76002818065445) true = box17156_13_gram74_right := by decide +kernel

private def box17156_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram74_left.bind (run row17156Orientation.signs 4 0xa276a672a276a641))).map Grid.toRows)
private def box17156_13_gram75_run0 : Option (Grid 12) := box17156_13_gram75_run0Rows.map Grid.ofRows
private theorem box17156_13_gram75_run0_eq : (box17156_13_gram74_left.bind (run row17156Orientation.signs 4 0xa276a672a276a641)) = box17156_13_gram75_run0 := by decide +kernel

private theorem box17156_13_gram75_run : box17156_13_gram74_left.bind (run row17156Orientation.signs 4 0xa276a672a276a641) = box17156_13_gram75_run0 :=
  box17156_13_gram75_run0_eq

private def box17156_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram75_run0 0 0 1 6 (-98162346027133) false).map Grid.toRows)
private def box17156_13_gram75_left : Option (Grid 12) := box17156_13_gram75_leftRows.map Grid.ofRows
private theorem box17156_13_gram75_left_eq : splitChild? row17156Orientation.signs box17156_13_gram75_run0 0 0 1 6 (-98162346027133) false = box17156_13_gram75_left := by decide +kernel

private def box17156_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram75_run0 0 0 1 6 (-98162346027133) true).map Grid.toRows)
private def box17156_13_gram75_right : Option (Grid 12) := box17156_13_gram75_rightRows.map Grid.ofRows
private theorem box17156_13_gram75_right_eq : splitChild? row17156Orientation.signs box17156_13_gram75_run0 0 0 1 6 (-98162346027133) true = box17156_13_gram75_right := by decide +kernel

private theorem box17156_13_gram76_run : box17156_13_gram75_left.bind (run row17156Orientation.signs 0 0x0) = box17156_13_gram75_left :=
  run_from_zero row17156Orientation.signs 0 box17156_13_gram75_left

private def box17156_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram75_left 0 0 1 2 (95091747333021) false).map Grid.toRows)
private def box17156_13_gram76_left : Option (Grid 12) := box17156_13_gram76_leftRows.map Grid.ofRows
private theorem box17156_13_gram76_left_eq : splitChild? row17156Orientation.signs box17156_13_gram75_left 0 0 1 2 (95091747333021) false = box17156_13_gram76_left := by decide +kernel

private def box17156_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram75_left 0 0 1 2 (95091747333021) true).map Grid.toRows)
private def box17156_13_gram76_right : Option (Grid 12) := box17156_13_gram76_rightRows.map Grid.ofRows
private theorem box17156_13_gram76_right_eq : splitChild? row17156Orientation.signs box17156_13_gram75_left 0 0 1 2 (95091747333021) true = box17156_13_gram76_right := by decide +kernel

private def box17156_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram76_left.bind (run row17156Orientation.signs 16 0x716470647432732171207064705274325132a032503282314321402173203210))).map Grid.toRows)
private def box17156_13_gram77_run0 : Option (Grid 12) := box17156_13_gram77_run0Rows.map Grid.ofRows
private theorem box17156_13_gram77_run0_eq : (box17156_13_gram76_left.bind (run row17156Orientation.signs 16 0x716470647432732171207064705274325132a032503282314321402173203210)) = box17156_13_gram77_run0 := by decide +kernel

private theorem box17156_13_gram77_run : box17156_13_gram76_left.bind (run row17156Orientation.signs 16 0x716470647432732171207064705274325132a032503282314321402173203210) = box17156_13_gram77_run0 :=
  box17156_13_gram77_run0_eq

private def box17156_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram77_run0 0 0 1 6 (-109242110007977) false).map Grid.toRows)
private def box17156_13_gram77_left : Option (Grid 12) := box17156_13_gram77_leftRows.map Grid.ofRows
private theorem box17156_13_gram77_left_eq : splitChild? row17156Orientation.signs box17156_13_gram77_run0 0 0 1 6 (-109242110007977) false = box17156_13_gram77_left := by decide +kernel

private def box17156_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram77_run0 0 0 1 6 (-109242110007977) true).map Grid.toRows)
private def box17156_13_gram77_right : Option (Grid 12) := box17156_13_gram77_rightRows.map Grid.ofRows
private theorem box17156_13_gram77_right_eq : splitChild? row17156Orientation.signs box17156_13_gram77_run0 0 0 1 6 (-109242110007977) true = box17156_13_gram77_right := by decide +kernel

private def box17156_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram77_left.bind (run row17156Orientation.signs 22 0x7064743273a182a1a271ba61a32173217120a16471647064a6727432a2717321712071647064743273217120))).map Grid.toRows)
private def box17156_13_gram78_run0 : Option (Grid 12) := box17156_13_gram78_run0Rows.map Grid.ofRows
private theorem box17156_13_gram78_run0_eq : (box17156_13_gram77_left.bind (run row17156Orientation.signs 22 0x7064743273a182a1a271ba61a32173217120a16471647064a6727432a2717321712071647064743273217120)) = box17156_13_gram78_run0 := by decide +kernel

private theorem box17156_13_gram78_run : box17156_13_gram77_left.bind (run row17156Orientation.signs 22 0x7064743273a182a1a271ba61a32173217120a16471647064a6727432a2717321712071647064743273217120) = box17156_13_gram78_run0 :=
  box17156_13_gram78_run0_eq

private def box17156_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram78_run0 0 0 1 2 (88614946018655) false).map Grid.toRows)
private def box17156_13_gram78_left : Option (Grid 12) := box17156_13_gram78_leftRows.map Grid.ofRows
private theorem box17156_13_gram78_left_eq : splitChild? row17156Orientation.signs box17156_13_gram78_run0 0 0 1 2 (88614946018655) false = box17156_13_gram78_left := by decide +kernel

private def box17156_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram78_run0 0 0 1 2 (88614946018655) true).map Grid.toRows)
private def box17156_13_gram78_right : Option (Grid 12) := box17156_13_gram78_rightRows.map Grid.ofRows
private theorem box17156_13_gram78_right_eq : splitChild? row17156Orientation.signs box17156_13_gram78_run0 0 0 1 2 (88614946018655) true = box17156_13_gram78_right := by decide +kernel

private def box17156_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram78_left.bind (run row17156Orientation.signs 32 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4a16471649143a672607287a182a1a2717461a641852170219460712082b5b2a4a1647164b243a672843274325132703282a1a271852173214321402171203210))).map Grid.toRows)
private def box17156_13_gram79_run0 : Option (Grid 12) := box17156_13_gram79_run0Rows.map Grid.ofRows
private theorem box17156_13_gram79_run0_eq : (box17156_13_gram78_left.bind (run row17156Orientation.signs 32 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4a16471649143a672607287a182a1a2717461a641852170219460712082b5b2a4a1647164b243a672843274325132703282a1a271852173214321402171203210)) = box17156_13_gram79_run0 := by decide +kernel

private def box17156_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram79_run0.bind (run row17156Orientation.signs 32 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4))).map Grid.toRows)
private def box17156_13_gram79_run32 : Option (Grid 12) := box17156_13_gram79_run32Rows.map Grid.ofRows
private theorem box17156_13_gram79_run32_eq : (box17156_13_gram79_run0.bind (run row17156Orientation.signs 32 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4)) = box17156_13_gram79_run32 := by decide +kernel

private def box17156_13_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram79_run32.bind (run row17156Orientation.signs 5 0xa296927692b5b2a3a983))).map Grid.toRows)
private def box17156_13_gram79_run64 : Option (Grid 12) := box17156_13_gram79_run64Rows.map Grid.ofRows
private theorem box17156_13_gram79_run64_eq : (box17156_13_gram79_run32.bind (run row17156Orientation.signs 5 0xa296927692b5b2a3a983)) = box17156_13_gram79_run64 := by decide +kernel

private theorem box17156_13_gram79_run : box17156_13_gram78_left.bind (run row17156Orientation.signs 69 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4a16471649143a672607287a182a1a2717461a641852170219460712082b5b2a4a1647164b243a672843274325132703282a1a271852173214321402171203210) = box17156_13_gram79_run64 :=
  run_from_eq row17156Orientation.signs 32 37 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4a16471649143a672607287a182a1a2717461a641852170219460712082b5b2a4a1647164b243a672843274325132703282a1a271852173214321402171203210 box17156_13_gram79_run0_eq (run_from_eq row17156Orientation.signs 32 5 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4 box17156_13_gram79_run32_eq (box17156_13_gram79_run64_eq))

def box17156_13_gram79 : Tree 12 := .close 69 0xa296927692b5b2a3a9839783a283b9739243a3827382a67287a1a281a2718721a321b3a882b5a1b4b7a4b2a4ba84a16484a2a672b132813282a19871a271852173219160b1a682b5b2a4a16471649143a672607287a182a1a2717461a641852170219460712082b5b2a4a1647164b243a672843274325132703282a1a271852173214321402171203210
private theorem box17156_13_gram79_checked : box17156_13_gram79.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram79_run (by decide +kernel)

private def box17156_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram78_right.bind (run row17156Orientation.signs 32 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5a1b4b2a4a983b1329871a2718521b1a682b5b2a4a1649163b243637287a182a1a671a27185217321432151977164916363727162743273216321923071203210))).map Grid.toRows)
private def box17156_13_gram80_run0 : Option (Grid 12) := box17156_13_gram80_run0Rows.map Grid.ofRows
private theorem box17156_13_gram80_run0_eq : (box17156_13_gram78_right.bind (run row17156Orientation.signs 32 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5a1b4b2a4a983b1329871a2718521b1a682b5b2a4a1649163b243637287a182a1a671a27185217321432151977164916363727162743273216321923071203210)) = box17156_13_gram80_run0 := by decide +kernel

private def box17156_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram80_run0.bind (run row17156Orientation.signs 12 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5))).map Grid.toRows)
private def box17156_13_gram80_run32 : Option (Grid 12) := box17156_13_gram80_run32Rows.map Grid.ofRows
private theorem box17156_13_gram80_run32_eq : (box17156_13_gram80_run0.bind (run row17156Orientation.signs 12 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5)) = box17156_13_gram80_run32 := by decide +kernel

private theorem box17156_13_gram80_run : box17156_13_gram78_right.bind (run row17156Orientation.signs 44 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5a1b4b2a4a983b1329871a2718521b1a682b5b2a4a1649163b243637287a182a1a671a27185217321432151977164916363727162743273216321923071203210) = box17156_13_gram80_run32 :=
  run_from_eq row17156Orientation.signs 32 12 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5a1b4b2a4a983b1329871a2718521b1a682b5b2a4a1649163b243637287a182a1a671a27185217321432151977164916363727162743273216321923071203210 box17156_13_gram80_run0_eq (box17156_13_gram80_run32_eq)

def box17156_13_gram80 : Tree 12 := .close 44 0x62a7a29592a3a983a382a971a271a641a521a321a5b882b5a1b4b2a4a983b1329871a2718521b1a682b5b2a4a1649163b243637287a182a1a671a27185217321432151977164916363727162743273216321923071203210
private theorem box17156_13_gram80_checked : box17156_13_gram80.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram80_run (by decide +kernel)

def box17156_13_gram78 : Tree 12 := .split 22 0x7064743273a182a1a271ba61a32173217120a16471647064a6727432a2717321712071647064743273217120 1 2 (88614946018655) box17156_13_gram79 box17156_13_gram80
private theorem box17156_13_gram78_checked : box17156_13_gram78.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram78_run box17156_13_gram78_left_eq box17156_13_gram78_right_eq box17156_13_gram79_checked box17156_13_gram80_checked

private def box17156_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram77_right.bind (run row17156Orientation.signs 32 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a1647164a064b042743287a1a671a6417321a0217120703273217164743273a1a3217120a276a16471647064b243736274325432a6714361a6416341732171206310))).map Grid.toRows)
private def box17156_13_gram81_run0 : Option (Grid 12) := box17156_13_gram81_run0Rows.map Grid.ofRows
private theorem box17156_13_gram81_run0_eq : (box17156_13_gram77_right.bind (run row17156Orientation.signs 32 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a1647164a064b042743287a1a671a6417321a0217120703273217164743273a1a3217120a276a16471647064b243736274325432a6714361a6416341732171206310)) = box17156_13_gram81_run0 := by decide +kernel

private def box17156_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram81_run0.bind (run row17156Orientation.signs 32 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a164))).map Grid.toRows)
private def box17156_13_gram81_run32 : Option (Grid 12) := box17156_13_gram81_run32Rows.map Grid.ofRows
private theorem box17156_13_gram81_run32_eq : (box17156_13_gram81_run0.bind (run row17156Orientation.signs 32 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a164)) = box17156_13_gram81_run32 := by decide +kernel

private def box17156_13_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram81_run32.bind (run row17156Orientation.signs 28 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a321))).map Grid.toRows)
private def box17156_13_gram81_run64 : Option (Grid 12) := box17156_13_gram81_run64Rows.map Grid.ofRows
private theorem box17156_13_gram81_run64_eq : (box17156_13_gram81_run32.bind (run row17156Orientation.signs 28 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a321)) = box17156_13_gram81_run64 := by decide +kernel

private theorem box17156_13_gram81_run : box17156_13_gram77_right.bind (run row17156Orientation.signs 92 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a1647164a064b042743287a1a671a6417321a0217120703273217164743273a1a3217120a276a16471647064b243736274325432a6714361a6416341732171206310) = box17156_13_gram81_run64 :=
  run_from_eq row17156Orientation.signs 32 60 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a1647164a064b042743287a1a671a6417321a0217120703273217164743273a1a3217120a276a16471647064b243736274325432a6714361a6416341732171206310 box17156_13_gram81_run0_eq (run_from_eq row17156Orientation.signs 32 28 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a164 box17156_13_gram81_run32_eq (box17156_13_gram81_run64_eq))

def box17156_13_gram81 : Tree 12 := .close 92 0xa175a1b451b4b15454b353a251a2a38254325132b3614361a521a32153216310a5b8a276b1a4a16453a2a382a671a6416031a5218521a32163b9a5b882b5b975a1b451b4b7a4b6a4b2a481b3b13282a1ba817461b3618521a27682b5b2a4b1a4a16482a1a6718571ba61a641b96074a6b1a6b0a6a276a1647164a064b042743287a1a671a6417321a0217120703273217164743273a1a3217120a276a16471647064b243736274325432a6714361a6416341732171206310
private theorem box17156_13_gram81_checked : box17156_13_gram81.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram81_run (by decide +kernel)

def box17156_13_gram77 : Tree 12 := .split 16 0x716470647432732171207064705274325132a032503282314321402173203210 1 6 (-109242110007977) box17156_13_gram78 box17156_13_gram81
private theorem box17156_13_gram77_checked : box17156_13_gram77.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram76_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram77_run box17156_13_gram77_left_eq box17156_13_gram77_right_eq box17156_13_gram78_checked box17156_13_gram81_checked

private def box17156_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram76_right.bind (run row17156Orientation.signs 32 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4a671a271ba61a641213071203210b1a6a1647164b24374327032a671732143212130732071203210716470647432732143214021213032107162213042103210))).map Grid.toRows)
private def box17156_13_gram82_run0 : Option (Grid 12) := box17156_13_gram82_run0Rows.map Grid.ofRows
private theorem box17156_13_gram82_run0_eq : (box17156_13_gram76_right.bind (run row17156Orientation.signs 32 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4a671a271ba61a641213071203210b1a6a1647164b24374327032a671732143212130732071203210716470647432732143214021213032107162213042103210)) = box17156_13_gram82_run0 := by decide +kernel

private def box17156_13_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram82_run0.bind (run row17156Orientation.signs 28 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4))).map Grid.toRows)
private def box17156_13_gram82_run32 : Option (Grid 12) := box17156_13_gram82_run32Rows.map Grid.ofRows
private theorem box17156_13_gram82_run32_eq : (box17156_13_gram82_run0.bind (run row17156Orientation.signs 28 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4)) = box17156_13_gram82_run32 := by decide +kernel

private theorem box17156_13_gram82_run : box17156_13_gram76_right.bind (run row17156Orientation.signs 60 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4a671a271ba61a641213071203210b1a6a1647164b24374327032a671732143212130732071203210716470647432732143214021213032107162213042103210) = box17156_13_gram82_run32 :=
  run_from_eq row17156Orientation.signs 32 28 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4a671a271ba61a641213071203210b1a6a1647164b24374327032a671732143212130732071203210716470647432732143214021213032107162213042103210 box17156_13_gram82_run0_eq (box17156_13_gram82_run32_eq)

private def box17156_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram82_run32 0 0 1 6 (-109242110007977) false).map Grid.toRows)
private def box17156_13_gram82_left : Option (Grid 12) := box17156_13_gram82_leftRows.map Grid.ofRows
private theorem box17156_13_gram82_left_eq : splitChild? row17156Orientation.signs box17156_13_gram82_run32 0 0 1 6 (-109242110007977) false = box17156_13_gram82_left := by decide +kernel

private def box17156_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_13_gram82_run32 0 0 1 6 (-109242110007977) true).map Grid.toRows)
private def box17156_13_gram82_right : Option (Grid 12) := box17156_13_gram82_rightRows.map Grid.ofRows
private theorem box17156_13_gram82_right_eq : splitChild? row17156Orientation.signs box17156_13_gram82_run32 0 0 1 6 (-109242110007977) true = box17156_13_gram82_right := by decide +kernel

private def box17156_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram82_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_13_gram83_run0 : Option (Grid 12) := box17156_13_gram83_run0Rows.map Grid.ofRows
private theorem box17156_13_gram83_run0_eq : (box17156_13_gram82_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_13_gram83_run0 := by decide +kernel

private theorem box17156_13_gram83_run : box17156_13_gram82_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_13_gram83_run0 :=
  box17156_13_gram83_run0_eq

def box17156_13_gram83 : Tree 12 := .close 1 0x6021
private theorem box17156_13_gram83_checked : box17156_13_gram83.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box17156_13_gram83_run (by decide +kernel)

private def box17156_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram82_right.bind (run row17156Orientation.signs 6 0x10b8b1a4a164a671ba61a641))).map Grid.toRows)
private def box17156_13_gram84_run0 : Option (Grid 12) := box17156_13_gram84_run0Rows.map Grid.ofRows
private theorem box17156_13_gram84_run0_eq : (box17156_13_gram82_right.bind (run row17156Orientation.signs 6 0x10b8b1a4a164a671ba61a641)) = box17156_13_gram84_run0 := by decide +kernel

private theorem box17156_13_gram84_run : box17156_13_gram82_right.bind (run row17156Orientation.signs 6 0x10b8b1a4a164a671ba61a641) = box17156_13_gram84_run0 :=
  box17156_13_gram84_run0_eq

def box17156_13_gram84 : Tree 12 := .close 6 0x10b8b1a4a164a671ba61a641
private theorem box17156_13_gram84_checked : box17156_13_gram84.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram84_run (by decide +kernel)

def box17156_13_gram82 : Tree 12 := .split 60 0xb1a6a1b4a164b132a671a641a1b4b2a4a164b132a671a271a1b4b2a4a164a671a271b1a6a1b4a164b243b1324321213071203210b1a6b2a4a671a271ba61a641213071203210b1a6a1647164b24374327032a671732143212130732071203210716470647432732143214021213032107162213042103210 1 6 (-109242110007977) box17156_13_gram83 box17156_13_gram84
private theorem box17156_13_gram82_checked : box17156_13_gram82.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram76_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram82_run box17156_13_gram82_left_eq box17156_13_gram82_right_eq box17156_13_gram83_checked box17156_13_gram84_checked

def box17156_13_gram76 : Tree 12 := .split 0 0x0 1 2 (95091747333021) box17156_13_gram77 box17156_13_gram82
private theorem box17156_13_gram76_checked : box17156_13_gram76.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram75_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram76_run box17156_13_gram76_left_eq box17156_13_gram76_right_eq box17156_13_gram77_checked box17156_13_gram82_checked

private def box17156_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram75_right.bind (run row17156Orientation.signs 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641))).map Grid.toRows)
private def box17156_13_gram85_run0 : Option (Grid 12) := box17156_13_gram85_run0Rows.map Grid.ofRows
private theorem box17156_13_gram85_run0_eq : (box17156_13_gram75_right.bind (run row17156Orientation.signs 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641)) = box17156_13_gram85_run0 := by decide +kernel

private theorem box17156_13_gram85_run : box17156_13_gram75_right.bind (run row17156Orientation.signs 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641) = box17156_13_gram85_run0 :=
  box17156_13_gram85_run0_eq

def box17156_13_gram85 : Tree 12 := .close 16 0x10b8b1a4a164a672ba61b1a6a276a164a672a641a276a164a672a276a672a641
private theorem box17156_13_gram85_checked : box17156_13_gram85.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram85_run (by decide +kernel)

def box17156_13_gram75 : Tree 12 := .split 4 0xa276a672a276a641 1 6 (-98162346027133) box17156_13_gram76 box17156_13_gram85
private theorem box17156_13_gram75_checked : box17156_13_gram75.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box17156_13_gram75_run box17156_13_gram75_left_eq box17156_13_gram75_right_eq box17156_13_gram76_checked box17156_13_gram85_checked

private def box17156_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_13_gram74_right.bind (run row17156Orientation.signs 2 0x62a7a641))).map Grid.toRows)
private def box17156_13_gram86_run0 : Option (Grid 12) := box17156_13_gram86_run0Rows.map Grid.ofRows
private theorem box17156_13_gram86_run0_eq : (box17156_13_gram74_right.bind (run row17156Orientation.signs 2 0x62a7a641)) = box17156_13_gram86_run0 := by decide +kernel

private theorem box17156_13_gram86_run : box17156_13_gram74_right.bind (run row17156Orientation.signs 2 0x62a7a641) = box17156_13_gram86_run0 :=
  box17156_13_gram86_run0_eq

def box17156_13_gram86 : Tree 12 := .close 2 0x62a7a641
private theorem box17156_13_gram86_checked : box17156_13_gram86.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box17156_13_gram86_run (by decide +kernel)

def box17156_13_gram74 : Tree 12 := .split 5 0x21303210514221303210 1 6 (-76002818065445) box17156_13_gram75 box17156_13_gram86
private theorem box17156_13_gram74_checked : box17156_13_gram74.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram74_run box17156_13_gram74_left_eq box17156_13_gram74_right_eq box17156_13_gram75_checked box17156_13_gram86_checked

def box17156_13_gram56 : Tree 12 := .split 0 0x0 1 2 (82138144704290) box17156_13_gram57 box17156_13_gram74
theorem box17156_13_gram56_checked : box17156_13_gram56.checkToFrom row17156Orientation.signs (fun _ => false) box17156_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box17156_13_gram56_run box17156_13_gram56_left_eq box17156_13_gram56_right_eq box17156_13_gram57_checked box17156_13_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
