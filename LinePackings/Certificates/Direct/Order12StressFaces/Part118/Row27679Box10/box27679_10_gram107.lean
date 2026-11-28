module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box10.Bounds

/-! # Gram checks for row 27679 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram51_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_10_gram107_run0 : Option (Grid 12) := box27679_10_gram107_run0Rows.map Grid.ofRows
private theorem box27679_10_gram107_run0_eq : (box27679_10_gram51_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_10_gram107_run0 := by decide +kernel

private theorem box27679_10_gram107_run : box27679_10_gram51_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_10_gram107_run0 :=
  box27679_10_gram107_run0_eq

private def box27679_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram107_run0 0 0 1 7 (-130510811413783) false).map Grid.toRows)
private def box27679_10_gram107_left : Option (Grid 12) := box27679_10_gram107_leftRows.map Grid.ofRows
private theorem box27679_10_gram107_left_eq : splitChild? row27679Orientation.signs box27679_10_gram107_run0 0 0 1 7 (-130510811413783) false = box27679_10_gram107_left := by decide +kernel

private def box27679_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram107_run0 0 0 1 7 (-130510811413783) true).map Grid.toRows)
private def box27679_10_gram107_right : Option (Grid 12) := box27679_10_gram107_rightRows.map Grid.ofRows
private theorem box27679_10_gram107_right_eq : splitChild? row27679Orientation.signs box27679_10_gram107_run0 0 0 1 7 (-130510811413783) true = box27679_10_gram107_right := by decide +kernel

private def box27679_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram107_left.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_10_gram108_run0 : Option (Grid 12) := box27679_10_gram108_run0Rows.map Grid.ofRows
private theorem box27679_10_gram108_run0_eq : (box27679_10_gram107_left.bind (run row27679Orientation.signs 1 0x7341)) = box27679_10_gram108_run0 := by decide +kernel

private theorem box27679_10_gram108_run : box27679_10_gram107_left.bind (run row27679Orientation.signs 1 0x7341) = box27679_10_gram108_run0 :=
  box27679_10_gram108_run0_eq

def box27679_10_gram108 : Tree 12 := .close 1 0x7341
private theorem box27679_10_gram108_checked : box27679_10_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram107_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram108_run (by decide +kernel)

private def box27679_10_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram107_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_10_gram109_run0 : Option (Grid 12) := box27679_10_gram109_run0Rows.map Grid.ofRows
private theorem box27679_10_gram109_run0_eq : (box27679_10_gram107_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_10_gram109_run0 := by decide +kernel

private theorem box27679_10_gram109_run : box27679_10_gram107_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_10_gram109_run0 :=
  box27679_10_gram109_run0_eq

private def box27679_10_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram109_run0 0 0 3 4 (182498181200663) false).map Grid.toRows)
private def box27679_10_gram109_left : Option (Grid 12) := box27679_10_gram109_leftRows.map Grid.ofRows
private theorem box27679_10_gram109_left_eq : splitChild? row27679Orientation.signs box27679_10_gram109_run0 0 0 3 4 (182498181200663) false = box27679_10_gram109_left := by decide +kernel

private def box27679_10_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram109_run0 0 0 3 4 (182498181200663) true).map Grid.toRows)
private def box27679_10_gram109_right : Option (Grid 12) := box27679_10_gram109_rightRows.map Grid.ofRows
private theorem box27679_10_gram109_right_eq : splitChild? row27679Orientation.signs box27679_10_gram109_run0 0 0 3 4 (182498181200663) true = box27679_10_gram109_right := by decide +kernel

private def box27679_10_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram109_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804370434031))).map Grid.toRows)
private def box27679_10_gram110_run0 : Option (Grid 12) := box27679_10_gram110_run0Rows.map Grid.ofRows
private theorem box27679_10_gram110_run0_eq : (box27679_10_gram109_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804370434031)) = box27679_10_gram110_run0 := by decide +kernel

private theorem box27679_10_gram110_run : box27679_10_gram109_left.bind (run row27679Orientation.signs 7 0xb490b08391439043804370434031) = box27679_10_gram110_run0 :=
  box27679_10_gram110_run0_eq

private def box27679_10_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram110_run0 0 0 1 7 (-114573172606132) false).map Grid.toRows)
private def box27679_10_gram110_left : Option (Grid 12) := box27679_10_gram110_leftRows.map Grid.ofRows
private theorem box27679_10_gram110_left_eq : splitChild? row27679Orientation.signs box27679_10_gram110_run0 0 0 1 7 (-114573172606132) false = box27679_10_gram110_left := by decide +kernel

private def box27679_10_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram110_run0 0 0 1 7 (-114573172606132) true).map Grid.toRows)
private def box27679_10_gram110_right : Option (Grid 12) := box27679_10_gram110_rightRows.map Grid.ofRows
private theorem box27679_10_gram110_right_eq : splitChild? row27679Orientation.signs box27679_10_gram110_run0 0 0 1 7 (-114573172606132) true = box27679_10_gram110_right := by decide +kernel

private def box27679_10_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram110_left.bind (run row27679Orientation.signs 32 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b4903270974075ba6397b584b084b793857390738073804370437632547170314031b4903270974075bab584b084b79381938573847398439743547143717341973175317031))).map Grid.toRows)
private def box27679_10_gram111_run0 : Option (Grid 12) := box27679_10_gram111_run0Rows.map Grid.ofRows
private theorem box27679_10_gram111_run0_eq : (box27679_10_gram110_left.bind (run row27679Orientation.signs 32 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b4903270974075ba6397b584b084b793857390738073804370437632547170314031b4903270974075bab584b084b79381938573847398439743547143717341973175317031)) = box27679_10_gram111_run0 := by decide +kernel

private def box27679_10_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram111_run0.bind (run row27679Orientation.signs 31 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b49032709740))).map Grid.toRows)
private def box27679_10_gram111_run32 : Option (Grid 12) := box27679_10_gram111_run32Rows.map Grid.ofRows
private theorem box27679_10_gram111_run32_eq : (box27679_10_gram111_run0.bind (run row27679Orientation.signs 31 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b49032709740)) = box27679_10_gram111_run32 := by decide +kernel

private theorem box27679_10_gram111_run : box27679_10_gram110_left.bind (run row27679Orientation.signs 63 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b4903270974075ba6397b584b084b793857390738073804370437632547170314031b4903270974075bab584b084b79381938573847398439743547143717341973175317031) = box27679_10_gram111_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b4903270974075ba6397b584b084b793857390738073804370437632547170314031b4903270974075bab584b084b79381938573847398439743547143717341973175317031 box27679_10_gram111_run0_eq (box27679_10_gram111_run32_eq)

def box27679_10_gram111 : Tree 12 := .close 63 0x327532655273756352637632537175bab5a76397b58476537632857154715371b790b490974075ba6397b584b0849073763285715471b790b4903270974075ba6397b584b084b793857390738073804370437632547170314031b4903270974075bab584b084b79381938573847398439743547143717341973175317031
private theorem box27679_10_gram111_checked : box27679_10_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram110_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram111_run (by decide +kernel)

private def box27679_10_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram110_right.bind (run row27679Orientation.signs 4 0x7031a38754717341))).map Grid.toRows)
private def box27679_10_gram112_run0 : Option (Grid 12) := box27679_10_gram112_run0Rows.map Grid.ofRows
private theorem box27679_10_gram112_run0_eq : (box27679_10_gram110_right.bind (run row27679Orientation.signs 4 0x7031a38754717341)) = box27679_10_gram112_run0 := by decide +kernel

private theorem box27679_10_gram112_run : box27679_10_gram110_right.bind (run row27679Orientation.signs 4 0x7031a38754717341) = box27679_10_gram112_run0 :=
  box27679_10_gram112_run0_eq

private def box27679_10_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram112_run0 0 0 3 4 (174358741249919) false).map Grid.toRows)
private def box27679_10_gram112_left : Option (Grid 12) := box27679_10_gram112_leftRows.map Grid.ofRows
private theorem box27679_10_gram112_left_eq : splitChild? row27679Orientation.signs box27679_10_gram112_run0 0 0 3 4 (174358741249919) false = box27679_10_gram112_left := by decide +kernel

private def box27679_10_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram112_run0 0 0 3 4 (174358741249919) true).map Grid.toRows)
private def box27679_10_gram112_right : Option (Grid 12) := box27679_10_gram112_rightRows.map Grid.ofRows
private theorem box27679_10_gram112_right_eq : splitChild? row27679Orientation.signs box27679_10_gram112_run0 0 0 3 4 (174358741249919) true = box27679_10_gram112_right := by decide +kernel

private def box27679_10_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram112_left.bind (run row27679Orientation.signs 32 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175bab5845471854175a3547175bab5845471b790b49075bab584b084b790b490a397b0848541b49032709740b0848193847398439743914390438043704354314031))).map Grid.toRows)
private def box27679_10_gram113_run0 : Option (Grid 12) := box27679_10_gram113_run0Rows.map Grid.ofRows
private theorem box27679_10_gram113_run0_eq : (box27679_10_gram112_left.bind (run row27679Orientation.signs 32 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175bab5845471854175a3547175bab5845471b790b49075bab584b084b790b490a397b0848541b49032709740b0848193847398439743914390438043704354314031)) = box27679_10_gram113_run0 := by decide +kernel

private def box27679_10_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram113_run0.bind (run row27679Orientation.signs 28 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175ba))).map Grid.toRows)
private def box27679_10_gram113_run32 : Option (Grid 12) := box27679_10_gram113_run32Rows.map Grid.ofRows
private theorem box27679_10_gram113_run32_eq : (box27679_10_gram113_run0.bind (run row27679Orientation.signs 28 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175ba)) = box27679_10_gram113_run32 := by decide +kernel

private theorem box27679_10_gram113_run : box27679_10_gram112_left.bind (run row27679Orientation.signs 60 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175bab5845471854175a3547175bab5845471b790b49075bab584b084b790b490a397b0848541b49032709740b0848193847398439743914390438043704354314031) = box27679_10_gram113_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175bab5845471854175a3547175bab5845471b790b49075bab584b084b790b490a397b0848541b49032709740b0848193847398439743914390438043704354314031 box27679_10_gram113_run0_eq (box27679_10_gram113_run32_eq)

private def box27679_10_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram113_run32 0 0 1 7 (-106604353202307) false).map Grid.toRows)
private def box27679_10_gram113_left : Option (Grid 12) := box27679_10_gram113_leftRows.map Grid.ofRows
private theorem box27679_10_gram113_left_eq : splitChild? row27679Orientation.signs box27679_10_gram113_run32 0 0 1 7 (-106604353202307) false = box27679_10_gram113_left := by decide +kernel

private def box27679_10_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_10_gram113_run32 0 0 1 7 (-106604353202307) true).map Grid.toRows)
private def box27679_10_gram113_right : Option (Grid 12) := box27679_10_gram113_rightRows.map Grid.ofRows
private theorem box27679_10_gram113_right_eq : splitChild? row27679Orientation.signs box27679_10_gram113_run32 0 0 1 7 (-106604353202307) true = box27679_10_gram113_right := by decide +kernel

private def box27679_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram113_left.bind (run row27679Orientation.signs 32 0x3275326552735372327075bab5a7639775965296b584927352737653763295718571547153717031b790b4903270974075ba6397b584b084b793b7838473974376328571547132717341973175317031))).map Grid.toRows)
private def box27679_10_gram114_run0 : Option (Grid 12) := box27679_10_gram114_run0Rows.map Grid.ofRows
private theorem box27679_10_gram114_run0_eq : (box27679_10_gram113_left.bind (run row27679Orientation.signs 32 0x3275326552735372327075bab5a7639775965296b584927352737653763295718571547153717031b790b4903270974075ba6397b584b084b793b7838473974376328571547132717341973175317031)) = box27679_10_gram114_run0 := by decide +kernel

private def box27679_10_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram114_run0.bind (run row27679Orientation.signs 8 0x3275326552735372327075bab5a76397))).map Grid.toRows)
private def box27679_10_gram114_run32 : Option (Grid 12) := box27679_10_gram114_run32Rows.map Grid.ofRows
private theorem box27679_10_gram114_run32_eq : (box27679_10_gram114_run0.bind (run row27679Orientation.signs 8 0x3275326552735372327075bab5a76397)) = box27679_10_gram114_run32 := by decide +kernel

private theorem box27679_10_gram114_run : box27679_10_gram113_left.bind (run row27679Orientation.signs 40 0x3275326552735372327075bab5a7639775965296b584927352737653763295718571547153717031b790b4903270974075ba6397b584b084b793b7838473974376328571547132717341973175317031) = box27679_10_gram114_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x3275326552735372327075bab5a7639775965296b584927352737653763295718571547153717031b790b4903270974075ba6397b584b084b793b7838473974376328571547132717341973175317031 box27679_10_gram114_run0_eq (box27679_10_gram114_run32_eq)

def box27679_10_gram114 : Tree 12 := .close 40 0x3275326552735372327075bab5a7639775965296b584927352737653763295718571547153717031b790b4903270974075ba6397b584b084b793b7838473974376328571547132717341973175317031
private theorem box27679_10_gram114_checked : box27679_10_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram113_left = true :=
  Tree.checkToFrom_close_eq box27679_10_gram114_run (by decide +kernel)

private def box27679_10_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram113_right.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b58452739571857154715371b790b49075ba7596b584b08492737632957185715471b790b4903270974075ba759676327031b79032709740b540b084847395715471974173417041504197317031))).map Grid.toRows)
private def box27679_10_gram115_run0 : Option (Grid 12) := box27679_10_gram115_run0Rows.map Grid.ofRows
private theorem box27679_10_gram115_run0_eq : (box27679_10_gram113_right.bind (run row27679Orientation.signs 32 0x7352537175bab5a775965296b58452739571857154715371b790b49075ba7596b584b08492737632957185715471b790b4903270974075ba759676327031b79032709740b540b084847395715471974173417041504197317031)) = box27679_10_gram115_run0 := by decide +kernel

private def box27679_10_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram115_run0.bind (run row27679Orientation.signs 13 0x7352537175bab5a775965296b58452739571857154715371b790))).map Grid.toRows)
private def box27679_10_gram115_run32 : Option (Grid 12) := box27679_10_gram115_run32Rows.map Grid.ofRows
private theorem box27679_10_gram115_run32_eq : (box27679_10_gram115_run0.bind (run row27679Orientation.signs 13 0x7352537175bab5a775965296b58452739571857154715371b790)) = box27679_10_gram115_run32 := by decide +kernel

private theorem box27679_10_gram115_run : box27679_10_gram113_right.bind (run row27679Orientation.signs 45 0x7352537175bab5a775965296b58452739571857154715371b790b49075ba7596b584b08492737632957185715471b790b4903270974075ba759676327031b79032709740b540b084847395715471974173417041504197317031) = box27679_10_gram115_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x7352537175bab5a775965296b58452739571857154715371b790b49075ba7596b584b08492737632957185715471b790b4903270974075ba759676327031b79032709740b540b084847395715471974173417041504197317031 box27679_10_gram115_run0_eq (box27679_10_gram115_run32_eq)

def box27679_10_gram115 : Tree 12 := .close 45 0x7352537175bab5a775965296b58452739571857154715371b790b49075ba7596b584b08492737632957185715471b790b4903270974075ba759676327031b79032709740b540b084847395715471974173417041504197317031
private theorem box27679_10_gram115_checked : box27679_10_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram113_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram115_run (by decide +kernel)

def box27679_10_gram113 : Tree 12 := .split 60 0x75bab790b540b08454715041b49075ba5471b54075bab08454715041b790b490b54075bab5845471854175bab584b08454718541504175bab5845471854175a3547175bab5845471b790b49075bab584b084b790b490a397b0848541b49032709740b0848193847398439743914390438043704354314031 1 7 (-106604353202307) box27679_10_gram114 box27679_10_gram115
private theorem box27679_10_gram113_checked : box27679_10_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram112_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram113_run box27679_10_gram113_left_eq box27679_10_gram113_right_eq box27679_10_gram114_checked box27679_10_gram115_checked

private def box27679_10_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram112_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_10_gram116_run0 : Option (Grid 12) := box27679_10_gram116_run0Rows.map Grid.ofRows
private theorem box27679_10_gram116_run0_eq : (box27679_10_gram112_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_10_gram116_run0 := by decide +kernel

private theorem box27679_10_gram116_run : box27679_10_gram112_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_10_gram116_run0 :=
  box27679_10_gram116_run0_eq

def box27679_10_gram116 : Tree 12 := .close 1 0x7043
private theorem box27679_10_gram116_checked : box27679_10_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram112_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram116_run (by decide +kernel)

def box27679_10_gram112 : Tree 12 := .split 4 0x7031a38754717341 3 4 (174358741249919) box27679_10_gram113 box27679_10_gram116
private theorem box27679_10_gram112_checked : box27679_10_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram110_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram112_run box27679_10_gram112_left_eq box27679_10_gram112_right_eq box27679_10_gram113_checked box27679_10_gram116_checked

def box27679_10_gram110 : Tree 12 := .split 7 0xb490b08391439043804370434031 1 7 (-114573172606132) box27679_10_gram111 box27679_10_gram112
private theorem box27679_10_gram110_checked : box27679_10_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram109_left = true :=
  Tree.checkToFrom_split_eq box27679_10_gram110_run box27679_10_gram110_left_eq box27679_10_gram110_right_eq box27679_10_gram111_checked box27679_10_gram112_checked

private def box27679_10_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_10_gram109_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_10_gram117_run0 : Option (Grid 12) := box27679_10_gram117_run0Rows.map Grid.ofRows
private theorem box27679_10_gram117_run0_eq : (box27679_10_gram109_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_10_gram117_run0 := by decide +kernel

private theorem box27679_10_gram117_run : box27679_10_gram109_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_10_gram117_run0 :=
  box27679_10_gram117_run0_eq

def box27679_10_gram117 : Tree 12 := .close 1 0x7043
private theorem box27679_10_gram117_checked : box27679_10_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram109_right = true :=
  Tree.checkToFrom_close_eq box27679_10_gram117_run (by decide +kernel)

def box27679_10_gram109 : Tree 12 := .split 1 0x7341 3 4 (182498181200663) box27679_10_gram110 box27679_10_gram117
private theorem box27679_10_gram109_checked : box27679_10_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram107_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram109_run box27679_10_gram109_left_eq box27679_10_gram109_right_eq box27679_10_gram110_checked box27679_10_gram117_checked

def box27679_10_gram107 : Tree 12 := .split 1 0xb384 1 7 (-130510811413783) box27679_10_gram108 box27679_10_gram109
theorem box27679_10_gram107_checked : box27679_10_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box27679_10_gram107_run box27679_10_gram107_left_eq box27679_10_gram107_right_eq box27679_10_gram108_checked box27679_10_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
