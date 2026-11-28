module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11395_12_start : Option (Grid 12) := box11395_12_startRows.map Grid.ofRows
private theorem box11395_12_start_eq : (some (angleStart row11395Pattern row11395Cuts (208221114021707, 208590549928640))) = box11395_12_start := by decide +kernel

private def box11395_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_start.bind (run row11395Orientation.signs 6 0x7081a1844253814363724381))).map Grid.toRows)
private def box11395_12_gram0_run0 : Option (Grid 12) := box11395_12_gram0_run0Rows.map Grid.ofRows
private theorem box11395_12_gram0_run0_eq : (box11395_12_start.bind (run row11395Orientation.signs 6 0x7081a1844253814363724381)) = box11395_12_gram0_run0 := by decide +kernel

private theorem box11395_12_gram0_run : box11395_12_start.bind (run row11395Orientation.signs 6 0x7081a1844253814363724381) = box11395_12_gram0_run0 :=
  box11395_12_gram0_run0_eq

private def box11395_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram0_run0 0 0 3 6 (69002299237205) false).map Grid.toRows)
private def box11395_12_gram0_left : Option (Grid 12) := box11395_12_gram0_leftRows.map Grid.ofRows
private theorem box11395_12_gram0_left_eq : splitChild? row11395Orientation.signs box11395_12_gram0_run0 0 0 3 6 (69002299237205) false = box11395_12_gram0_left := by decide +kernel

private def box11395_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram0_run0 0 0 3 6 (69002299237205) true).map Grid.toRows)
private def box11395_12_gram0_right : Option (Grid 12) := box11395_12_gram0_rightRows.map Grid.ofRows
private theorem box11395_12_gram0_right_eq : splitChild? row11395Orientation.signs box11395_12_gram0_run0 0 0 3 6 (69002299237205) true = box11395_12_gram0_right := by decide +kernel

private theorem box11395_12_gram1_run : box11395_12_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram0_left

private def box11395_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram0_left 0 0 3 6 (-791826108512) false).map Grid.toRows)
private def box11395_12_gram1_left : Option (Grid 12) := box11395_12_gram1_leftRows.map Grid.ofRows
private theorem box11395_12_gram1_left_eq : splitChild? row11395Orientation.signs box11395_12_gram0_left 0 0 3 6 (-791826108512) false = box11395_12_gram1_left := by decide +kernel

private def box11395_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram0_left 0 0 3 6 (-791826108512) true).map Grid.toRows)
private def box11395_12_gram1_right : Option (Grid 12) := box11395_12_gram1_rightRows.map Grid.ofRows
private theorem box11395_12_gram1_right_eq : splitChild? row11395Orientation.signs box11395_12_gram0_left 0 0 3 6 (-791826108512) true = box11395_12_gram1_right := by decide +kernel

private def box11395_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653))).map Grid.toRows)
private def box11395_12_gram2_run0 : Option (Grid 12) := box11395_12_gram2_run0Rows.map Grid.ofRows
private theorem box11395_12_gram2_run0_eq : (box11395_12_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653)) = box11395_12_gram2_run0 := by decide +kernel

private theorem box11395_12_gram2_run : box11395_12_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653) = box11395_12_gram2_run0 :=
  box11395_12_gram2_run0_eq

private def box11395_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram2_run0 0 0 2 3 (61787388937863) false).map Grid.toRows)
private def box11395_12_gram2_left : Option (Grid 12) := box11395_12_gram2_leftRows.map Grid.ofRows
private theorem box11395_12_gram2_left_eq : splitChild? row11395Orientation.signs box11395_12_gram2_run0 0 0 2 3 (61787388937863) false = box11395_12_gram2_left := by decide +kernel

private def box11395_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram2_run0 0 0 2 3 (61787388937863) true).map Grid.toRows)
private def box11395_12_gram2_right : Option (Grid 12) := box11395_12_gram2_rightRows.map Grid.ofRows
private theorem box11395_12_gram2_right_eq : splitChild? row11395Orientation.signs box11395_12_gram2_run0 0 0 2 3 (61787388937863) true = box11395_12_gram2_right := by decide +kernel

private def box11395_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram2_left.bind (run row11395Orientation.signs 16 0x64524031a582a3726372a1726172a271a2767285867376538253653282712130))).map Grid.toRows)
private def box11395_12_gram3_run0 : Option (Grid 12) := box11395_12_gram3_run0Rows.map Grid.ofRows
private theorem box11395_12_gram3_run0_eq : (box11395_12_gram2_left.bind (run row11395Orientation.signs 16 0x64524031a582a3726372a1726172a271a2767285867376538253653282712130)) = box11395_12_gram3_run0 := by decide +kernel

private theorem box11395_12_gram3_run : box11395_12_gram2_left.bind (run row11395Orientation.signs 16 0x64524031a582a3726372a1726172a271a2767285867376538253653282712130) = box11395_12_gram3_run0 :=
  box11395_12_gram3_run0_eq

private def box11395_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram3_run0 0 0 3 6 (-33383047754268) false).map Grid.toRows)
private def box11395_12_gram3_left : Option (Grid 12) := box11395_12_gram3_leftRows.map Grid.ofRows
private theorem box11395_12_gram3_left_eq : splitChild? row11395Orientation.signs box11395_12_gram3_run0 0 0 3 6 (-33383047754268) false = box11395_12_gram3_left := by decide +kernel

private def box11395_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram3_run0 0 0 3 6 (-33383047754268) true).map Grid.toRows)
private def box11395_12_gram3_right : Option (Grid 12) := box11395_12_gram3_rightRows.map Grid.ofRows
private theorem box11395_12_gram3_right_eq : splitChild? row11395Orientation.signs box11395_12_gram3_run0 0 0 3 6 (-33383047754268) true = box11395_12_gram3_right := by decide +kernel

private def box11395_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram3_left.bind (run row11395Orientation.signs 32 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653765382534253b372a1726532b13271326132a27143612130321096b861a721a7b376b276a276b176a176a365a58386736573b263865376536453645265326132))).map Grid.toRows)
private def box11395_12_gram4_run0 : Option (Grid 12) := box11395_12_gram4_run0Rows.map Grid.ofRows
private theorem box11395_12_gram4_run0_eq : (box11395_12_gram3_left.bind (run row11395Orientation.signs 32 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653765382534253b372a1726532b13271326132a27143612130321096b861a721a7b376b276a276b176a176a365a58386736573b263865376536453645265326132)) = box11395_12_gram4_run0 := by decide +kernel

private def box11395_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram4_run0.bind (run row11395Orientation.signs 29 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653))).map Grid.toRows)
private def box11395_12_gram4_run32 : Option (Grid 12) := box11395_12_gram4_run32Rows.map Grid.ofRows
private theorem box11395_12_gram4_run32_eq : (box11395_12_gram4_run0.bind (run row11395Orientation.signs 29 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653)) = box11395_12_gram4_run32 := by decide +kernel

private theorem box11395_12_gram4_run : box11395_12_gram3_left.bind (run row11395Orientation.signs 61 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653765382534253b372a1726532b13271326132a27143612130321096b861a721a7b376b276a276b176a176a365a58386736573b263865376536453645265326132) = box11395_12_gram4_run32 :=
  run_from_eq row11395Orientation.signs 32 29 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653765382534253b372a1726532b13271326132a27143612130321096b861a721a7b376b276a276b176a176a365a58386736573b263865376536453645265326132 box11395_12_gram4_run0_eq (box11395_12_gram4_run32_eq)

def box11395_12_gram4 : Tree 12 := .close 61 0x21949274915451632163745342537432913293a13261632143212130321092b893a861a791b698a695a692a6a365a583b263b163716321638653765382534253b372a1726532b13271326132a27143612130321096b861a721a7b376b276a276b176a176a365a58386736573b263865376536453645265326132
private theorem box11395_12_gram4_checked : box11395_12_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram4_run (by decide +kernel)

private theorem box11395_12_gram5_run : box11395_12_gram3_right.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram3_right :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram3_right

private def box11395_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram3_right 0 0 2 3 (44187775211160) false).map Grid.toRows)
private def box11395_12_gram5_left : Option (Grid 12) := box11395_12_gram5_leftRows.map Grid.ofRows
private theorem box11395_12_gram5_left_eq : splitChild? row11395Orientation.signs box11395_12_gram3_right 0 0 2 3 (44187775211160) false = box11395_12_gram5_left := by decide +kernel

private def box11395_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram3_right 0 0 2 3 (44187775211160) true).map Grid.toRows)
private def box11395_12_gram5_right : Option (Grid 12) := box11395_12_gram5_rightRows.map Grid.ofRows
private theorem box11395_12_gram5_right_eq : splitChild? row11395Orientation.signs box11395_12_gram3_right 0 0 2 3 (44187775211160) true = box11395_12_gram5_right := by decide +kernel

private def box11395_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram5_left.bind (run row11395Orientation.signs 32 0x43a993b6a475936474536453436164a993a8a475a5837453645374324321a365a583216342534361645096b861a7a365a583865376536453a17250626532643271326132603250322130))).map Grid.toRows)
private def box11395_12_gram6_run0 : Option (Grid 12) := box11395_12_gram6_run0Rows.map Grid.ofRows
private theorem box11395_12_gram6_run0_eq : (box11395_12_gram5_left.bind (run row11395Orientation.signs 32 0x43a993b6a475936474536453436164a993a8a475a5837453645374324321a365a583216342534361645096b861a7a365a583865376536453a17250626532643271326132603250322130)) = box11395_12_gram6_run0 := by decide +kernel

private def box11395_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram6_run0.bind (run row11395Orientation.signs 5 0x43a993b6a47593647453))).map Grid.toRows)
private def box11395_12_gram6_run32 : Option (Grid 12) := box11395_12_gram6_run32Rows.map Grid.ofRows
private theorem box11395_12_gram6_run32_eq : (box11395_12_gram6_run0.bind (run row11395Orientation.signs 5 0x43a993b6a47593647453)) = box11395_12_gram6_run32 := by decide +kernel

private theorem box11395_12_gram6_run : box11395_12_gram5_left.bind (run row11395Orientation.signs 37 0x43a993b6a475936474536453436164a993a8a475a5837453645374324321a365a583216342534361645096b861a7a365a583865376536453a17250626532643271326132603250322130) = box11395_12_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 5 0x43a993b6a475936474536453436164a993a8a475a5837453645374324321a365a583216342534361645096b861a7a365a583865376536453a17250626532643271326132603250322130 box11395_12_gram6_run0_eq (box11395_12_gram6_run32_eq)

def box11395_12_gram6 : Tree 12 := .close 37 0x43a993b6a475936474536453436164a993a8a475a5837453645374324321a365a583216342534361645096b861a7a365a583865376536453a17250626532643271326132603250322130
private theorem box11395_12_gram6_checked : box11395_12_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram6_run (by decide +kernel)

private def box11395_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram7_run0 : Option (Grid 12) := box11395_12_gram7_run0Rows.map Grid.ofRows
private theorem box11395_12_gram7_run0_eq : (box11395_12_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram7_run0 := by decide +kernel

private theorem box11395_12_gram7_run : box11395_12_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram7_run0 :=
  box11395_12_gram7_run0_eq

def box11395_12_gram7 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram7_checked : box11395_12_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram7_run (by decide +kernel)

def box11395_12_gram5 : Tree 12 := .split 0 0x0 2 3 (44187775211160) box11395_12_gram6 box11395_12_gram7
private theorem box11395_12_gram5_checked : box11395_12_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram5_run box11395_12_gram5_left_eq box11395_12_gram5_right_eq box11395_12_gram6_checked box11395_12_gram7_checked

def box11395_12_gram3 : Tree 12 := .split 16 0x64524031a582a3726372a1726172a271a2767285867376538253653282712130 3 6 (-33383047754268) box11395_12_gram4 box11395_12_gram5
private theorem box11395_12_gram3_checked : box11395_12_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram3_run box11395_12_gram3_left_eq box11395_12_gram3_right_eq box11395_12_gram4_checked box11395_12_gram5_checked

private def box11395_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram8_run0 : Option (Grid 12) := box11395_12_gram8_run0Rows.map Grid.ofRows
private theorem box11395_12_gram8_run0_eq : (box11395_12_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram8_run0 := by decide +kernel

private theorem box11395_12_gram8_run : box11395_12_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram8_run0 :=
  box11395_12_gram8_run0_eq

def box11395_12_gram8 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram8_checked : box11395_12_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram8_run (by decide +kernel)

def box11395_12_gram2 : Tree 12 := .split 3 0x327661737653 2 3 (61787388937863) box11395_12_gram3 box11395_12_gram8
private theorem box11395_12_gram2_checked : box11395_12_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram2_run box11395_12_gram2_left_eq box11395_12_gram2_right_eq box11395_12_gram3_checked box11395_12_gram8_checked

private def box11395_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram1_right.bind (run row11395Orientation.signs 1 0x6573))).map Grid.toRows)
private def box11395_12_gram9_run0 : Option (Grid 12) := box11395_12_gram9_run0Rows.map Grid.ofRows
private theorem box11395_12_gram9_run0_eq : (box11395_12_gram1_right.bind (run row11395Orientation.signs 1 0x6573)) = box11395_12_gram9_run0 := by decide +kernel

private theorem box11395_12_gram9_run : box11395_12_gram1_right.bind (run row11395Orientation.signs 1 0x6573) = box11395_12_gram9_run0 :=
  box11395_12_gram9_run0_eq

private def box11395_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram9_run0 0 0 2 3 (81900538326630) false).map Grid.toRows)
private def box11395_12_gram9_left : Option (Grid 12) := box11395_12_gram9_leftRows.map Grid.ofRows
private theorem box11395_12_gram9_left_eq : splitChild? row11395Orientation.signs box11395_12_gram9_run0 0 0 2 3 (81900538326630) false = box11395_12_gram9_left := by decide +kernel

private def box11395_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram9_run0 0 0 2 3 (81900538326630) true).map Grid.toRows)
private def box11395_12_gram9_right : Option (Grid 12) := box11395_12_gram9_rightRows.map Grid.ofRows
private theorem box11395_12_gram9_right_eq : splitChild? row11395Orientation.signs box11395_12_gram9_run0 0 0 2 3 (81900538326630) true = box11395_12_gram9_right := by decide +kernel

private theorem box11395_12_gram10_run : box11395_12_gram9_left.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram9_left :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram9_left

private def box11395_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram9_left 0 0 3 6 (34105236564346) false).map Grid.toRows)
private def box11395_12_gram10_left : Option (Grid 12) := box11395_12_gram10_leftRows.map Grid.ofRows
private theorem box11395_12_gram10_left_eq : splitChild? row11395Orientation.signs box11395_12_gram9_left 0 0 3 6 (34105236564346) false = box11395_12_gram10_left := by decide +kernel

private def box11395_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram9_left 0 0 3 6 (34105236564346) true).map Grid.toRows)
private def box11395_12_gram10_right : Option (Grid 12) := box11395_12_gram10_rightRows.map Grid.ofRows
private theorem box11395_12_gram10_right_eq : splitChild? row11395Orientation.signs box11395_12_gram9_left 0 0 3 6 (34105236564346) true = box11395_12_gram10_right := by decide +kernel

private def box11395_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram10_left.bind (run row11395Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box11395_12_gram11_run0 : Option (Grid 12) := box11395_12_gram11_run0Rows.map Grid.ofRows
private theorem box11395_12_gram11_run0_eq : (box11395_12_gram10_left.bind (run row11395Orientation.signs 2 0x61306032)) = box11395_12_gram11_run0 := by decide +kernel

private theorem box11395_12_gram11_run : box11395_12_gram10_left.bind (run row11395Orientation.signs 2 0x61306032) = box11395_12_gram11_run0 :=
  box11395_12_gram11_run0_eq

private def box11395_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram11_run0 0 0 2 3 (54244349905544) false).map Grid.toRows)
private def box11395_12_gram11_left : Option (Grid 12) := box11395_12_gram11_leftRows.map Grid.ofRows
private theorem box11395_12_gram11_left_eq : splitChild? row11395Orientation.signs box11395_12_gram11_run0 0 0 2 3 (54244349905544) false = box11395_12_gram11_left := by decide +kernel

private def box11395_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram11_run0 0 0 2 3 (54244349905544) true).map Grid.toRows)
private def box11395_12_gram11_right : Option (Grid 12) := box11395_12_gram11_rightRows.map Grid.ofRows
private theorem box11395_12_gram11_right_eq : splitChild? row11395Orientation.signs box11395_12_gram11_run0 0 0 2 3 (54244349905544) true = box11395_12_gram11_right := by decide +kernel

private def box11395_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3724031b263b372438181704210b263b3727081b2638143b3724381a27140318170b263b372a172b263b372b263b37271327032a286b276728586537653825364526532827140212130))).map Grid.toRows)
private def box11395_12_gram12_run0 : Option (Grid 12) := box11395_12_gram12_run0Rows.map Grid.ofRows
private theorem box11395_12_gram12_run0_eq : (box11395_12_gram11_left.bind (run row11395Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3724031b263b372438181704210b263b3727081b2638143b3724381a27140318170b263b372a172b263b372b263b37271327032a286b276728586537653825364526532827140212130)) = box11395_12_gram12_run0 := by decide +kernel

private def box11395_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram12_run0.bind (run row11395Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724381))).map Grid.toRows)
private def box11395_12_gram12_run32 : Option (Grid 12) := box11395_12_gram12_run32Rows.map Grid.ofRows
private theorem box11395_12_gram12_run32_eq : (box11395_12_gram12_run0.bind (run row11395Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b3724031b263b3724381)) = box11395_12_gram12_run32 := by decide +kernel

private theorem box11395_12_gram12_run : box11395_12_gram11_left.bind (run row11395Orientation.signs 46 0xb263b372b263b372b263b372b263b372b263b3724031b263b372438181704210b263b3727081b2638143b3724381a27140318170b263b372a172b263b372b263b37271327032a286b276728586537653825364526532827140212130) = box11395_12_gram12_run32 :=
  run_from_eq row11395Orientation.signs 32 14 0xb263b372b263b372b263b372b263b372b263b3724031b263b372438181704210b263b3727081b2638143b3724381a27140318170b263b372a172b263b372b263b37271327032a286b276728586537653825364526532827140212130 box11395_12_gram12_run0_eq (box11395_12_gram12_run32_eq)

private def box11395_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram12_run32 0 0 3 6 (16656705227917) false).map Grid.toRows)
private def box11395_12_gram12_left : Option (Grid 12) := box11395_12_gram12_leftRows.map Grid.ofRows
private theorem box11395_12_gram12_left_eq : splitChild? row11395Orientation.signs box11395_12_gram12_run32 0 0 3 6 (16656705227917) false = box11395_12_gram12_left := by decide +kernel

private def box11395_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram12_run32 0 0 3 6 (16656705227917) true).map Grid.toRows)
private def box11395_12_gram12_right : Option (Grid 12) := box11395_12_gram12_rightRows.map Grid.ofRows
private theorem box11395_12_gram12_right_eq : splitChild? row11395Orientation.signs box11395_12_gram12_run32 0 0 3 6 (16656705227917) true = box11395_12_gram12_right := by decide +kernel

private def box11395_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram12_left.bind (run row11395Orientation.signs 32 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72b372b480a4b964a8b263b063ba72b372a2714031b480a4b9b084b263b063ba72b372a1724381b480a286b084b2638163b06386537653b3726532643261326032))).map Grid.toRows)
private def box11395_12_gram13_run0 : Option (Grid 12) := box11395_12_gram13_run0Rows.map Grid.ofRows
private theorem box11395_12_gram13_run0_eq : (box11395_12_gram12_left.bind (run row11395Orientation.signs 32 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72b372b480a4b964a8b263b063ba72b372a2714031b480a4b9b084b263b063ba72b372a1724381b480a286b084b2638163b06386537653b3726532643261326032)) = box11395_12_gram13_run0 := by decide +kernel

private def box11395_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram13_run0.bind (run row11395Orientation.signs 28 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72))).map Grid.toRows)
private def box11395_12_gram13_run32 : Option (Grid 12) := box11395_12_gram13_run32Rows.map Grid.ofRows
private theorem box11395_12_gram13_run32_eq : (box11395_12_gram13_run0.bind (run row11395Orientation.signs 28 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72)) = box11395_12_gram13_run32 := by decide +kernel

private theorem box11395_12_gram13_run : box11395_12_gram12_left.bind (run row11395Orientation.signs 60 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72b372b480a4b964a8b263b063ba72b372a2714031b480a4b9b084b263b063ba72b372a1724381b480a286b084b2638163b06386537653b3726532643261326032) = box11395_12_gram13_run32 :=
  run_from_eq row11395Orientation.signs 32 28 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72b372b480a4b964a8b263b063ba72b372a2714031b480a4b9b084b263b063ba72b372a1724381b480a286b084b2638163b06386537653b3726532643261326032 box11395_12_gram13_run0_eq (box11395_12_gram13_run32_eq)

def box11395_12_gram13 : Tree 12 := .close 60 0x6430431064a884a6a4868475436586a4746384537453645340314310a4b964a843654063ba724031b4804310a4b964a8b263b0634063ba72b372b480a4b964a8b263b063ba72b372a2714031b480a4b9b084b263b063ba72b372a1724381b480a286b084b2638163b06386537653b3726532643261326032
private theorem box11395_12_gram13_checked : box11395_12_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram13_run (by decide +kernel)

private def box11395_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram12_right.bind (run row11395Orientation.signs 20 0x30414365406364a8a4b9ba72b480b263b063b3724381a286b084b2638163b0638653653264326132))).map Grid.toRows)
private def box11395_12_gram14_run0 : Option (Grid 12) := box11395_12_gram14_run0Rows.map Grid.ofRows
private theorem box11395_12_gram14_run0_eq : (box11395_12_gram12_right.bind (run row11395Orientation.signs 20 0x30414365406364a8a4b9ba72b480b263b063b3724381a286b084b2638163b0638653653264326132)) = box11395_12_gram14_run0 := by decide +kernel

private theorem box11395_12_gram14_run : box11395_12_gram12_right.bind (run row11395Orientation.signs 20 0x30414365406364a8a4b9ba72b480b263b063b3724381a286b084b2638163b0638653653264326132) = box11395_12_gram14_run0 :=
  box11395_12_gram14_run0_eq

def box11395_12_gram14 : Tree 12 := .close 20 0x30414365406364a8a4b9ba72b480b263b063b3724381a286b084b2638163b0638653653264326132
private theorem box11395_12_gram14_checked : box11395_12_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram14_run (by decide +kernel)

def box11395_12_gram12 : Tree 12 := .split 46 0xb263b372b263b372b263b372b263b372b263b3724031b263b372438181704210b263b3727081b2638143b3724381a27140318170b263b372a172b263b372b263b37271327032a286b276728586537653825364526532827140212130 3 6 (16656705227917) box11395_12_gram13 box11395_12_gram14
private theorem box11395_12_gram12_checked : box11395_12_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram12_run box11395_12_gram12_left_eq box11395_12_gram12_right_eq box11395_12_gram13_checked box11395_12_gram14_checked

private def box11395_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram15_run0 : Option (Grid 12) := box11395_12_gram15_run0Rows.map Grid.ofRows
private theorem box11395_12_gram15_run0_eq : (box11395_12_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram15_run0 := by decide +kernel

private theorem box11395_12_gram15_run : box11395_12_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram15_run0 :=
  box11395_12_gram15_run0_eq

def box11395_12_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram15_checked : box11395_12_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram15_run (by decide +kernel)

def box11395_12_gram11 : Tree 12 := .split 2 0x61306032 2 3 (54244349905544) box11395_12_gram12 box11395_12_gram15
private theorem box11395_12_gram11_checked : box11395_12_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram11_run box11395_12_gram11_left_eq box11395_12_gram11_right_eq box11395_12_gram12_checked box11395_12_gram15_checked

private def box11395_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram10_right.bind (run row11395Orientation.signs 3 0x645265326130))).map Grid.toRows)
private def box11395_12_gram16_run0 : Option (Grid 12) := box11395_12_gram16_run0Rows.map Grid.ofRows
private theorem box11395_12_gram16_run0_eq : (box11395_12_gram10_right.bind (run row11395Orientation.signs 3 0x645265326130)) = box11395_12_gram16_run0 := by decide +kernel

private theorem box11395_12_gram16_run : box11395_12_gram10_right.bind (run row11395Orientation.signs 3 0x645265326130) = box11395_12_gram16_run0 :=
  box11395_12_gram16_run0_eq

private def box11395_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram16_run0 0 0 2 3 (54244349905544) false).map Grid.toRows)
private def box11395_12_gram16_left : Option (Grid 12) := box11395_12_gram16_leftRows.map Grid.ofRows
private theorem box11395_12_gram16_left_eq : splitChild? row11395Orientation.signs box11395_12_gram16_run0 0 0 2 3 (54244349905544) false = box11395_12_gram16_left := by decide +kernel

private def box11395_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram16_run0 0 0 2 3 (54244349905544) true).map Grid.toRows)
private def box11395_12_gram16_right : Option (Grid 12) := box11395_12_gram16_rightRows.map Grid.ofRows
private theorem box11395_12_gram16_right_eq : splitChild? row11395Orientation.signs box11395_12_gram16_run0 0 0 2 3 (54244349905544) true = box11395_12_gram16_right := by decide +kernel

private def box11395_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram16_left.bind (run row11395Orientation.signs 29 0xb263b372b263b372b084b263b372b072b263b372b263b3724031b263b37243818170b2638143b3724381b2767285765382536532703282712130))).map Grid.toRows)
private def box11395_12_gram17_run0 : Option (Grid 12) := box11395_12_gram17_run0Rows.map Grid.ofRows
private theorem box11395_12_gram17_run0_eq : (box11395_12_gram16_left.bind (run row11395Orientation.signs 29 0xb263b372b263b372b084b263b372b072b263b372b263b3724031b263b37243818170b2638143b3724381b2767285765382536532703282712130)) = box11395_12_gram17_run0 := by decide +kernel

private theorem box11395_12_gram17_run : box11395_12_gram16_left.bind (run row11395Orientation.signs 29 0xb263b372b263b372b084b263b372b072b263b372b263b3724031b263b37243818170b2638143b3724381b2767285765382536532703282712130) = box11395_12_gram17_run0 :=
  box11395_12_gram17_run0_eq

private def box11395_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram17_run0 0 0 3 6 (51553767900775) false).map Grid.toRows)
private def box11395_12_gram17_left : Option (Grid 12) := box11395_12_gram17_leftRows.map Grid.ofRows
private theorem box11395_12_gram17_left_eq : splitChild? row11395Orientation.signs box11395_12_gram17_run0 0 0 3 6 (51553767900775) false = box11395_12_gram17_left := by decide +kernel

private def box11395_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram17_run0 0 0 3 6 (51553767900775) true).map Grid.toRows)
private def box11395_12_gram17_right : Option (Grid 12) := box11395_12_gram17_rightRows.map Grid.ofRows
private theorem box11395_12_gram17_right_eq : splitChild? row11395Orientation.signs box11395_12_gram17_run0 0 0 3 6 (51553767900775) true = box11395_12_gram17_right := by decide +kernel

private def box11395_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram17_left.bind (run row11395Orientation.signs 32 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b864a8b08480b3b263b063ba72b37264324031b4804310a4b940b880b3b263b063ba72b3724031b480431040b8a286b08480b3b263b0638653b37265326032b480))).map Grid.toRows)
private def box11395_12_gram18_run0 : Option (Grid 12) := box11395_12_gram18_run0Rows.map Grid.ofRows
private theorem box11395_12_gram18_run0_eq : (box11395_12_gram17_left.bind (run row11395Orientation.signs 32 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b864a8b08480b3b263b063ba72b37264324031b4804310a4b940b880b3b263b063ba72b3724031b480431040b8a286b08480b3b263b0638653b37265326032b480)) = box11395_12_gram18_run0 := by decide +kernel

private def box11395_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram18_run0.bind (run row11395Orientation.signs 32 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b8))).map Grid.toRows)
private def box11395_12_gram18_run32 : Option (Grid 12) := box11395_12_gram18_run32Rows.map Grid.ofRows
private theorem box11395_12_gram18_run32_eq : (box11395_12_gram18_run0.bind (run row11395Orientation.signs 32 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b8)) = box11395_12_gram18_run32 := by decide +kernel

private def box11395_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram18_run32.bind (run row11395Orientation.signs 2 0xb4a9a486))).map Grid.toRows)
private def box11395_12_gram18_run64 : Option (Grid 12) := box11395_12_gram18_run64Rows.map Grid.ofRows
private theorem box11395_12_gram18_run64_eq : (box11395_12_gram18_run32.bind (run row11395Orientation.signs 2 0xb4a9a486)) = box11395_12_gram18_run64 := by decide +kernel

private theorem box11395_12_gram18_run : box11395_12_gram17_left.bind (run row11395Orientation.signs 66 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b864a8b08480b3b263b063ba72b37264324031b4804310a4b940b880b3b263b063ba72b3724031b480431040b8a286b08480b3b263b0638653b37265326032b480) = box11395_12_gram18_run64 :=
  run_from_eq row11395Orientation.signs 32 34 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b864a8b08480b3b263b063ba72b37264324031b4804310a4b940b880b3b263b063ba72b3724031b480431040b8a286b08480b3b263b0638653b37265326032b480 box11395_12_gram18_run0_eq (run_from_eq row11395Orientation.signs 32 2 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b8 box11395_12_gram18_run32_eq (box11395_12_gram18_run64_eq))

def box11395_12_gram18 : Tree 12 := .close 66 0xb4a9a486b475847586a4b5638653845374536453b3726532324174802140431042104365426340634031431040b864a84365b08480b3b063b3724031b4804310a4b940b864a8b08480b3b263b063ba72b37264324031b4804310a4b940b880b3b263b063ba72b3724031b480431040b8a286b08480b3b263b0638653b37265326032b480
private theorem box11395_12_gram18_checked : box11395_12_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram18_run (by decide +kernel)

private def box11395_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram17_right.bind (run row11395Orientation.signs 32 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b372b480a286b263b06386537653b37265326032))).map Grid.toRows)
private def box11395_12_gram19_run0 : Option (Grid 12) := box11395_12_gram19_run0Rows.map Grid.ofRows
private theorem box11395_12_gram19_run0_eq : (box11395_12_gram17_right.bind (run row11395Orientation.signs 32 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b372b480a286b263b06386537653b37265326032)) = box11395_12_gram19_run0 := by decide +kernel

private def box11395_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram19_run0.bind (run row11395Orientation.signs 32 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8))).map Grid.toRows)
private def box11395_12_gram19_run32 : Option (Grid 12) := box11395_12_gram19_run32Rows.map Grid.ofRows
private theorem box11395_12_gram19_run32_eq : (box11395_12_gram19_run0.bind (run row11395Orientation.signs 32 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8)) = box11395_12_gram19_run32 := by decide +kernel

private def box11395_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram19_run32.bind (run row11395Orientation.signs 15 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2))).map Grid.toRows)
private def box11395_12_gram19_run64 : Option (Grid 12) := box11395_12_gram19_run64Rows.map Grid.ofRows
private theorem box11395_12_gram19_run64_eq : (box11395_12_gram19_run32.bind (run row11395Orientation.signs 15 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2)) = box11395_12_gram19_run64 := by decide +kernel

private theorem box11395_12_gram19_run : box11395_12_gram17_right.bind (run row11395Orientation.signs 79 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b372b480a286b263b06386537653b37265326032) = box11395_12_gram19_run64 :=
  run_from_eq row11395Orientation.signs 32 47 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b372b480a286b263b06386537653b37265326032 box11395_12_gram19_run0_eq (run_from_eq row11395Orientation.signs 32 15 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8 box11395_12_gram19_run32_eq (box11395_12_gram19_run64_eq))

private def box11395_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram19_run64 0 0 2 3 (40416255695001) false).map Grid.toRows)
private def box11395_12_gram19_left : Option (Grid 12) := box11395_12_gram19_leftRows.map Grid.ofRows
private theorem box11395_12_gram19_left_eq : splitChild? row11395Orientation.signs box11395_12_gram19_run64 0 0 2 3 (40416255695001) false = box11395_12_gram19_left := by decide +kernel

private def box11395_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram19_run64 0 0 2 3 (40416255695001) true).map Grid.toRows)
private def box11395_12_gram19_right : Option (Grid 12) := box11395_12_gram19_rightRows.map Grid.ofRows
private theorem box11395_12_gram19_right_eq : splitChild? row11395Orientation.signs box11395_12_gram19_run64 0 0 2 3 (40416255695001) true = box11395_12_gram19_right := by decide +kernel

private def box11395_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram19_left.bind (run row11395Orientation.signs 32 0x215442b35183b26381638143614343b2b37264324310b4a940b864a842b7a48674b57285b875b4758475b08464b380b3b563b263b063865384537453645382534253b543b372b5326532b432743261326032403143212130))).map Grid.toRows)
private def box11395_12_gram20_run0 : Option (Grid 12) := box11395_12_gram20_run0Rows.map Grid.ofRows
private theorem box11395_12_gram20_run0_eq : (box11395_12_gram19_left.bind (run row11395Orientation.signs 32 0x215442b35183b26381638143614343b2b37264324310b4a940b864a842b7a48674b57285b875b4758475b08464b380b3b563b263b063865384537453645382534253b543b372b5326532b432743261326032403143212130)) = box11395_12_gram20_run0 := by decide +kernel

private def box11395_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram20_run0.bind (run row11395Orientation.signs 12 0x215442b35183b26381638143614343b2b37264324310b4a9))).map Grid.toRows)
private def box11395_12_gram20_run32 : Option (Grid 12) := box11395_12_gram20_run32Rows.map Grid.ofRows
private theorem box11395_12_gram20_run32_eq : (box11395_12_gram20_run0.bind (run row11395Orientation.signs 12 0x215442b35183b26381638143614343b2b37264324310b4a9)) = box11395_12_gram20_run32 := by decide +kernel

private theorem box11395_12_gram20_run : box11395_12_gram19_left.bind (run row11395Orientation.signs 44 0x215442b35183b26381638143614343b2b37264324310b4a940b864a842b7a48674b57285b875b4758475b08464b380b3b563b263b063865384537453645382534253b543b372b5326532b432743261326032403143212130) = box11395_12_gram20_run32 :=
  run_from_eq row11395Orientation.signs 32 12 0x215442b35183b26381638143614343b2b37264324310b4a940b864a842b7a48674b57285b875b4758475b08464b380b3b563b263b063865384537453645382534253b543b372b5326532b432743261326032403143212130 box11395_12_gram20_run0_eq (box11395_12_gram20_run32_eq)

def box11395_12_gram20 : Tree 12 := .close 44 0x215442b35183b26381638143614343b2b37264324310b4a940b864a842b7a48674b57285b875b4758475b08464b380b3b563b263b063865384537453645382534253b543b372b5326532b432743261326032403143212130
private theorem box11395_12_gram20_checked : box11395_12_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram20_run (by decide +kernel)

private def box11395_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram21_run0 : Option (Grid 12) := box11395_12_gram21_run0Rows.map Grid.ofRows
private theorem box11395_12_gram21_run0_eq : (box11395_12_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram21_run0 := by decide +kernel

private theorem box11395_12_gram21_run : box11395_12_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram21_run0 :=
  box11395_12_gram21_run0_eq

def box11395_12_gram21 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram21_checked : box11395_12_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram21_run (by decide +kernel)

def box11395_12_gram19 : Tree 12 := .split 79 0x4253ba724310a4b940b84031b480431040b8ba76b08480b3b263b06376b2ba72b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b8b08480b3b263b063b372b480a286b263b06386537653b37265326032 2 3 (40416255695001) box11395_12_gram20 box11395_12_gram21
private theorem box11395_12_gram19_checked : box11395_12_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram19_run box11395_12_gram19_left_eq box11395_12_gram19_right_eq box11395_12_gram20_checked box11395_12_gram21_checked

def box11395_12_gram17 : Tree 12 := .split 29 0xb263b372b263b372b084b263b372b072b263b372b263b3724031b263b37243818170b2638143b3724381b2767285765382536532703282712130 3 6 (51553767900775) box11395_12_gram18 box11395_12_gram19
private theorem box11395_12_gram17_checked : box11395_12_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram17_run box11395_12_gram17_left_eq box11395_12_gram17_right_eq box11395_12_gram18_checked box11395_12_gram19_checked

private def box11395_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram22_run0 : Option (Grid 12) := box11395_12_gram22_run0Rows.map Grid.ofRows
private theorem box11395_12_gram22_run0_eq : (box11395_12_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram22_run0 := by decide +kernel

private theorem box11395_12_gram22_run : box11395_12_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram22_run0 :=
  box11395_12_gram22_run0_eq

def box11395_12_gram22 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram22_checked : box11395_12_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram22_run (by decide +kernel)

def box11395_12_gram16 : Tree 12 := .split 3 0x645265326130 2 3 (54244349905544) box11395_12_gram17 box11395_12_gram22
private theorem box11395_12_gram16_checked : box11395_12_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram16_run box11395_12_gram16_left_eq box11395_12_gram16_right_eq box11395_12_gram17_checked box11395_12_gram22_checked

def box11395_12_gram10 : Tree 12 := .split 0 0x0 3 6 (34105236564346) box11395_12_gram11 box11395_12_gram16
private theorem box11395_12_gram10_checked : box11395_12_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram10_run box11395_12_gram10_left_eq box11395_12_gram10_right_eq box11395_12_gram11_checked box11395_12_gram16_checked

private def box11395_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram9_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_12_gram23_run0 : Option (Grid 12) := box11395_12_gram23_run0Rows.map Grid.ofRows
private theorem box11395_12_gram23_run0_eq : (box11395_12_gram9_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_12_gram23_run0 := by decide +kernel

private theorem box11395_12_gram23_run : box11395_12_gram9_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_12_gram23_run0 :=
  box11395_12_gram23_run0_eq

def box11395_12_gram23 : Tree 12 := .close 1 0x7230
private theorem box11395_12_gram23_checked : box11395_12_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram23_run (by decide +kernel)

def box11395_12_gram9 : Tree 12 := .split 1 0x6573 2 3 (81900538326630) box11395_12_gram10 box11395_12_gram23
private theorem box11395_12_gram9_checked : box11395_12_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram9_run box11395_12_gram9_left_eq box11395_12_gram9_right_eq box11395_12_gram10_checked box11395_12_gram23_checked

def box11395_12_gram1 : Tree 12 := .split 0 0x0 3 6 (-791826108512) box11395_12_gram2 box11395_12_gram9
private theorem box11395_12_gram1_checked : box11395_12_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram1_run box11395_12_gram1_left_eq box11395_12_gram1_right_eq box11395_12_gram2_checked box11395_12_gram9_checked

private theorem box11395_12_gram24_run : box11395_12_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram0_right

private def box11395_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram0_right 0 0 3 6 (138796424582922) false).map Grid.toRows)
private def box11395_12_gram24_left : Option (Grid 12) := box11395_12_gram24_leftRows.map Grid.ofRows
private theorem box11395_12_gram24_left_eq : splitChild? row11395Orientation.signs box11395_12_gram0_right 0 0 3 6 (138796424582922) false = box11395_12_gram24_left := by decide +kernel

private def box11395_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram0_right 0 0 3 6 (138796424582922) true).map Grid.toRows)
private def box11395_12_gram24_right : Option (Grid 12) := box11395_12_gram24_rightRows.map Grid.ofRows
private theorem box11395_12_gram24_right_eq : splitChild? row11395Orientation.signs box11395_12_gram0_right 0 0 3 6 (138796424582922) true = box11395_12_gram24_right := by decide +kernel

private theorem box11395_12_gram25_run : box11395_12_gram24_left.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram24_left :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram24_left

private def box11395_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram24_left 0 0 2 3 (81900538326630) false).map Grid.toRows)
private def box11395_12_gram25_left : Option (Grid 12) := box11395_12_gram25_leftRows.map Grid.ofRows
private theorem box11395_12_gram25_left_eq : splitChild? row11395Orientation.signs box11395_12_gram24_left 0 0 2 3 (81900538326630) false = box11395_12_gram25_left := by decide +kernel

private def box11395_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram24_left 0 0 2 3 (81900538326630) true).map Grid.toRows)
private def box11395_12_gram25_right : Option (Grid 12) := box11395_12_gram25_rightRows.map Grid.ofRows
private theorem box11395_12_gram25_right_eq : splitChild? row11395Orientation.signs box11395_12_gram24_left 0 0 2 3 (81900538326630) true = box11395_12_gram25_right := by decide +kernel

private theorem box11395_12_gram26_run : box11395_12_gram25_left.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram25_left :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram25_left

private def box11395_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram25_left 0 0 3 6 (103899361910063) false).map Grid.toRows)
private def box11395_12_gram26_left : Option (Grid 12) := box11395_12_gram26_leftRows.map Grid.ofRows
private theorem box11395_12_gram26_left_eq : splitChild? row11395Orientation.signs box11395_12_gram25_left 0 0 3 6 (103899361910063) false = box11395_12_gram26_left := by decide +kernel

private def box11395_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram25_left 0 0 3 6 (103899361910063) true).map Grid.toRows)
private def box11395_12_gram26_right : Option (Grid 12) := box11395_12_gram26_rightRows.map Grid.ofRows
private theorem box11395_12_gram26_right_eq : splitChild? row11395Orientation.signs box11395_12_gram25_left 0 0 3 6 (103899361910063) true = box11395_12_gram26_right := by decide +kernel

private theorem box11395_12_gram27_run : box11395_12_gram26_left.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram26_left :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram26_left

private def box11395_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram26_left 0 0 2 3 (54244349905544) false).map Grid.toRows)
private def box11395_12_gram27_left : Option (Grid 12) := box11395_12_gram27_leftRows.map Grid.ofRows
private theorem box11395_12_gram27_left_eq : splitChild? row11395Orientation.signs box11395_12_gram26_left 0 0 2 3 (54244349905544) false = box11395_12_gram27_left := by decide +kernel

private def box11395_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram26_left 0 0 2 3 (54244349905544) true).map Grid.toRows)
private def box11395_12_gram27_right : Option (Grid 12) := box11395_12_gram27_rightRows.map Grid.ofRows
private theorem box11395_12_gram27_right_eq : splitChild? row11395Orientation.signs box11395_12_gram26_left 0 0 2 3 (54244349905544) true = box11395_12_gram27_right := by decide +kernel

private def box11395_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram27_left.bind (run row11395Orientation.signs 26 0xb084b263b372b072b480b263b372b072b263b372b263b372b263b3724031703243818170b2767285765382537632703282712130))).map Grid.toRows)
private def box11395_12_gram28_run0 : Option (Grid 12) := box11395_12_gram28_run0Rows.map Grid.ofRows
private theorem box11395_12_gram28_run0_eq : (box11395_12_gram27_left.bind (run row11395Orientation.signs 26 0xb084b263b372b072b480b263b372b072b263b372b263b372b263b3724031703243818170b2767285765382537632703282712130)) = box11395_12_gram28_run0 := by decide +kernel

private theorem box11395_12_gram28_run : box11395_12_gram27_left.bind (run row11395Orientation.signs 26 0xb084b263b372b072b480b263b372b072b263b372b263b372b263b3724031703243818170b2767285765382537632703282712130) = box11395_12_gram28_run0 :=
  box11395_12_gram28_run0_eq

private def box11395_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram28_run0 0 0 3 6 (86450830573634) false).map Grid.toRows)
private def box11395_12_gram28_left : Option (Grid 12) := box11395_12_gram28_leftRows.map Grid.ofRows
private theorem box11395_12_gram28_left_eq : splitChild? row11395Orientation.signs box11395_12_gram28_run0 0 0 3 6 (86450830573634) false = box11395_12_gram28_left := by decide +kernel

private def box11395_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram28_run0 0 0 3 6 (86450830573634) true).map Grid.toRows)
private def box11395_12_gram28_right : Option (Grid 12) := box11395_12_gram28_rightRows.map Grid.ofRows
private theorem box11395_12_gram28_right_eq : splitChild? row11395Orientation.signs box11395_12_gram28_run0 0 0 3 6 (86450830573634) true = box11395_12_gram28_right := by decide +kernel

private def box11395_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram28_left.bind (run row11395Orientation.signs 32 0xb0634253b3724031431040b8b08480b3b2634031b480431040b8b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b480b263b063b3726032))).map Grid.toRows)
private def box11395_12_gram29_run0 : Option (Grid 12) := box11395_12_gram29_run0Rows.map Grid.ofRows
private theorem box11395_12_gram29_run0_eq : (box11395_12_gram28_left.bind (run row11395Orientation.signs 32 0xb0634253b3724031431040b8b08480b3b2634031b480431040b8b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b480b263b063b3726032)) = box11395_12_gram29_run0 := by decide +kernel

private def box11395_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram29_run0.bind (run row11395Orientation.signs 5 0xb0634253b37240314310))).map Grid.toRows)
private def box11395_12_gram29_run32 : Option (Grid 12) := box11395_12_gram29_run32Rows.map Grid.ofRows
private theorem box11395_12_gram29_run32_eq : (box11395_12_gram29_run0.bind (run row11395Orientation.signs 5 0xb0634253b37240314310)) = box11395_12_gram29_run32 := by decide +kernel

private theorem box11395_12_gram29_run : box11395_12_gram28_left.bind (run row11395Orientation.signs 37 0xb0634253b3724031431040b8b08480b3b2634031b480431040b8b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b480b263b063b3726032) = box11395_12_gram29_run32 :=
  run_from_eq row11395Orientation.signs 32 5 0xb0634253b3724031431040b8b08480b3b2634031b480431040b8b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b480b263b063b3726032 box11395_12_gram29_run0_eq (box11395_12_gram29_run32_eq)

private def box11395_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram29_run32 0 0 2 3 (40416255695001) false).map Grid.toRows)
private def box11395_12_gram29_left : Option (Grid 12) := box11395_12_gram29_leftRows.map Grid.ofRows
private theorem box11395_12_gram29_left_eq : splitChild? row11395Orientation.signs box11395_12_gram29_run32 0 0 2 3 (40416255695001) false = box11395_12_gram29_left := by decide +kernel

private def box11395_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram29_run32 0 0 2 3 (40416255695001) true).map Grid.toRows)
private def box11395_12_gram29_right : Option (Grid 12) := box11395_12_gram29_rightRows.map Grid.ofRows
private theorem box11395_12_gram29_right_eq : splitChild? row11395Orientation.signs box11395_12_gram29_run32 0 0 2 3 (40416255695001) true = box11395_12_gram29_right := by decide +kernel

private def box11395_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram29_left.bind (run row11395Orientation.signs 32 0x21b721b4b15451b3b563b263b4534253b543b372b362b1327132431040b87285b875b084b15480b3b873b573b563b263b0638253b372b36265325132603240314321b4802130))).map Grid.toRows)
private def box11395_12_gram30_run0 : Option (Grid 12) := box11395_12_gram30_run0Rows.map Grid.ofRows
private theorem box11395_12_gram30_run0_eq : (box11395_12_gram29_left.bind (run row11395Orientation.signs 32 0x21b721b4b15451b3b563b263b4534253b543b372b362b1327132431040b87285b875b084b15480b3b873b573b563b263b0638253b372b36265325132603240314321b4802130)) = box11395_12_gram30_run0 := by decide +kernel

private def box11395_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram30_run0.bind (run row11395Orientation.signs 3 0x21b721b4b154))).map Grid.toRows)
private def box11395_12_gram30_run32 : Option (Grid 12) := box11395_12_gram30_run32Rows.map Grid.ofRows
private theorem box11395_12_gram30_run32_eq : (box11395_12_gram30_run0.bind (run row11395Orientation.signs 3 0x21b721b4b154)) = box11395_12_gram30_run32 := by decide +kernel

private theorem box11395_12_gram30_run : box11395_12_gram29_left.bind (run row11395Orientation.signs 35 0x21b721b4b15451b3b563b263b4534253b543b372b362b1327132431040b87285b875b084b15480b3b873b573b563b263b0638253b372b36265325132603240314321b4802130) = box11395_12_gram30_run32 :=
  run_from_eq row11395Orientation.signs 32 3 0x21b721b4b15451b3b563b263b4534253b543b372b362b1327132431040b87285b875b084b15480b3b873b573b563b263b0638253b372b36265325132603240314321b4802130 box11395_12_gram30_run0_eq (box11395_12_gram30_run32_eq)

def box11395_12_gram30 : Tree 12 := .close 35 0x21b721b4b15451b3b563b263b4534253b543b372b362b1327132431040b87285b875b084b15480b3b873b573b563b263b0638253b372b36265325132603240314321b4802130
private theorem box11395_12_gram30_checked : box11395_12_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram30_run (by decide +kernel)

private def box11395_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram29_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram31_run0 : Option (Grid 12) := box11395_12_gram31_run0Rows.map Grid.ofRows
private theorem box11395_12_gram31_run0_eq : (box11395_12_gram29_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram31_run0 := by decide +kernel

private theorem box11395_12_gram31_run : box11395_12_gram29_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram31_run0 :=
  box11395_12_gram31_run0_eq

def box11395_12_gram31 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram31_checked : box11395_12_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram31_run (by decide +kernel)

def box11395_12_gram29 : Tree 12 := .split 37 0xb0634253b3724031431040b8b08480b3b2634031b480431040b8b063b3724031b480431040b8b08480b3b263b063b3724031b480431040b880b3b263b063b372b480b263b063b3726032 2 3 (40416255695001) box11395_12_gram30 box11395_12_gram31
private theorem box11395_12_gram29_checked : box11395_12_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram29_run box11395_12_gram29_left_eq box11395_12_gram29_right_eq box11395_12_gram30_checked box11395_12_gram31_checked

private def box11395_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram28_right.bind (run row11395Orientation.signs 20 0x324121304320421032b64253b37240312130431040b832b6b08480b3b873b263b063b372b362b480))).map Grid.toRows)
private def box11395_12_gram32_run0 : Option (Grid 12) := box11395_12_gram32_run0Rows.map Grid.ofRows
private theorem box11395_12_gram32_run0_eq : (box11395_12_gram28_right.bind (run row11395Orientation.signs 20 0x324121304320421032b64253b37240312130431040b832b6b08480b3b873b263b063b372b362b480)) = box11395_12_gram32_run0 := by decide +kernel

private theorem box11395_12_gram32_run : box11395_12_gram28_right.bind (run row11395Orientation.signs 20 0x324121304320421032b64253b37240312130431040b832b6b08480b3b873b263b063b372b362b480) = box11395_12_gram32_run0 :=
  box11395_12_gram32_run0_eq

def box11395_12_gram32 : Tree 12 := .close 20 0x324121304320421032b64253b37240312130431040b832b6b08480b3b873b263b063b372b362b480
private theorem box11395_12_gram32_checked : box11395_12_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram32_run (by decide +kernel)

def box11395_12_gram28 : Tree 12 := .split 26 0xb084b263b372b072b480b263b372b072b263b372b263b372b263b3724031703243818170b2767285765382537632703282712130 3 6 (86450830573634) box11395_12_gram29 box11395_12_gram32
private theorem box11395_12_gram28_checked : box11395_12_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram28_run box11395_12_gram28_left_eq box11395_12_gram28_right_eq box11395_12_gram29_checked box11395_12_gram32_checked

private def box11395_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram33_run0 : Option (Grid 12) := box11395_12_gram33_run0Rows.map Grid.ofRows
private theorem box11395_12_gram33_run0_eq : (box11395_12_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram33_run0 := by decide +kernel

private theorem box11395_12_gram33_run : box11395_12_gram27_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram33_run0 :=
  box11395_12_gram33_run0_eq

def box11395_12_gram33 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram33_checked : box11395_12_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram33_run (by decide +kernel)

def box11395_12_gram27 : Tree 12 := .split 0 0x0 2 3 (54244349905544) box11395_12_gram28 box11395_12_gram33
private theorem box11395_12_gram27_checked : box11395_12_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram27_run box11395_12_gram27_left_eq box11395_12_gram27_right_eq box11395_12_gram28_checked box11395_12_gram33_checked

private theorem box11395_12_gram34_run : box11395_12_gram26_right.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram26_right :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram26_right

private def box11395_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram26_right 0 0 2 3 (54244349905544) false).map Grid.toRows)
private def box11395_12_gram34_left : Option (Grid 12) := box11395_12_gram34_leftRows.map Grid.ofRows
private theorem box11395_12_gram34_left_eq : splitChild? row11395Orientation.signs box11395_12_gram26_right 0 0 2 3 (54244349905544) false = box11395_12_gram34_left := by decide +kernel

private def box11395_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram26_right 0 0 2 3 (54244349905544) true).map Grid.toRows)
private def box11395_12_gram34_right : Option (Grid 12) := box11395_12_gram34_rightRows.map Grid.ofRows
private theorem box11395_12_gram34_right_eq : splitChild? row11395Orientation.signs box11395_12_gram26_right 0 0 2 3 (54244349905544) true = box11395_12_gram34_right := by decide +kernel

private def box11395_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram34_left.bind (run row11395Orientation.signs 21 0x32b6b285b573b372b36232b6b263b372b362b286b2638653b3726532b276728565738253763282712130))).map Grid.toRows)
private def box11395_12_gram35_run0 : Option (Grid 12) := box11395_12_gram35_run0Rows.map Grid.ofRows
private theorem box11395_12_gram35_run0_eq : (box11395_12_gram34_left.bind (run row11395Orientation.signs 21 0x32b6b285b573b372b36232b6b263b372b362b286b2638653b3726532b276728565738253763282712130)) = box11395_12_gram35_run0 := by decide +kernel

private theorem box11395_12_gram35_run : box11395_12_gram34_left.bind (run row11395Orientation.signs 21 0x32b6b285b573b372b36232b6b263b372b362b286b2638653b3726532b276728565738253763282712130) = box11395_12_gram35_run0 :=
  box11395_12_gram35_run0_eq

def box11395_12_gram35 : Tree 12 := .close 21 0x32b6b285b573b372b36232b6b263b372b362b286b2638653b3726532b276728565738253763282712130
private theorem box11395_12_gram35_checked : box11395_12_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram35_run (by decide +kernel)

private def box11395_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram34_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram36_run0 : Option (Grid 12) := box11395_12_gram36_run0Rows.map Grid.ofRows
private theorem box11395_12_gram36_run0_eq : (box11395_12_gram34_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram36_run0 := by decide +kernel

private theorem box11395_12_gram36_run : box11395_12_gram34_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram36_run0 :=
  box11395_12_gram36_run0_eq

def box11395_12_gram36 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram36_checked : box11395_12_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram36_run (by decide +kernel)

def box11395_12_gram34 : Tree 12 := .split 0 0x0 2 3 (54244349905544) box11395_12_gram35 box11395_12_gram36
private theorem box11395_12_gram34_checked : box11395_12_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram34_run box11395_12_gram34_left_eq box11395_12_gram34_right_eq box11395_12_gram35_checked box11395_12_gram36_checked

def box11395_12_gram26 : Tree 12 := .split 0 0x0 3 6 (103899361910063) box11395_12_gram27 box11395_12_gram34
private theorem box11395_12_gram26_checked : box11395_12_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram26_run box11395_12_gram26_left_eq box11395_12_gram26_right_eq box11395_12_gram27_checked box11395_12_gram34_checked

private def box11395_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram25_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_12_gram37_run0 : Option (Grid 12) := box11395_12_gram37_run0Rows.map Grid.ofRows
private theorem box11395_12_gram37_run0_eq : (box11395_12_gram25_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_12_gram37_run0 := by decide +kernel

private theorem box11395_12_gram37_run : box11395_12_gram25_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_12_gram37_run0 :=
  box11395_12_gram37_run0_eq

def box11395_12_gram37 : Tree 12 := .close 1 0x7230
private theorem box11395_12_gram37_checked : box11395_12_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram37_run (by decide +kernel)

def box11395_12_gram25 : Tree 12 := .split 0 0x0 2 3 (81900538326630) box11395_12_gram26 box11395_12_gram37
private theorem box11395_12_gram25_checked : box11395_12_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram25_run box11395_12_gram25_left_eq box11395_12_gram25_right_eq box11395_12_gram26_checked box11395_12_gram37_checked

private theorem box11395_12_gram38_run : box11395_12_gram24_right.bind (run row11395Orientation.signs 0 0x0) = box11395_12_gram24_right :=
  run_from_zero row11395Orientation.signs 0 box11395_12_gram24_right

private def box11395_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram24_right 0 0 2 3 (81900538326630) false).map Grid.toRows)
private def box11395_12_gram38_left : Option (Grid 12) := box11395_12_gram38_leftRows.map Grid.ofRows
private theorem box11395_12_gram38_left_eq : splitChild? row11395Orientation.signs box11395_12_gram24_right 0 0 2 3 (81900538326630) false = box11395_12_gram38_left := by decide +kernel

private def box11395_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram24_right 0 0 2 3 (81900538326630) true).map Grid.toRows)
private def box11395_12_gram38_right : Option (Grid 12) := box11395_12_gram38_rightRows.map Grid.ofRows
private theorem box11395_12_gram38_right_eq : splitChild? row11395Orientation.signs box11395_12_gram24_right 0 0 2 3 (81900538326630) true = box11395_12_gram38_right := by decide +kernel

private def box11395_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram38_left.bind (run row11395Orientation.signs 3 0x725360322130))).map Grid.toRows)
private def box11395_12_gram39_run0 : Option (Grid 12) := box11395_12_gram39_run0Rows.map Grid.ofRows
private theorem box11395_12_gram39_run0_eq : (box11395_12_gram38_left.bind (run row11395Orientation.signs 3 0x725360322130)) = box11395_12_gram39_run0 := by decide +kernel

private theorem box11395_12_gram39_run : box11395_12_gram38_left.bind (run row11395Orientation.signs 3 0x725360322130) = box11395_12_gram39_run0 :=
  box11395_12_gram39_run0_eq

private def box11395_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram39_run0 0 0 3 6 (173693487255781) false).map Grid.toRows)
private def box11395_12_gram39_left : Option (Grid 12) := box11395_12_gram39_leftRows.map Grid.ofRows
private theorem box11395_12_gram39_left_eq : splitChild? row11395Orientation.signs box11395_12_gram39_run0 0 0 3 6 (173693487255781) false = box11395_12_gram39_left := by decide +kernel

private def box11395_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram39_run0 0 0 3 6 (173693487255781) true).map Grid.toRows)
private def box11395_12_gram39_right : Option (Grid 12) := box11395_12_gram39_rightRows.map Grid.ofRows
private theorem box11395_12_gram39_right_eq : splitChild? row11395Orientation.signs box11395_12_gram39_run0 0 0 3 6 (173693487255781) true = box11395_12_gram39_right := by decide +kernel

private def box11395_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram39_left.bind (run row11395Orientation.signs 15 0xb27665827621728561838673825382717183814343817683658381636130))).map Grid.toRows)
private def box11395_12_gram40_run0 : Option (Grid 12) := box11395_12_gram40_run0Rows.map Grid.ofRows
private theorem box11395_12_gram40_run0_eq : (box11395_12_gram39_left.bind (run row11395Orientation.signs 15 0xb27665827621728561838673825382717183814343817683658381636130)) = box11395_12_gram40_run0 := by decide +kernel

private theorem box11395_12_gram40_run : box11395_12_gram39_left.bind (run row11395Orientation.signs 15 0xb27665827621728561838673825382717183814343817683658381636130) = box11395_12_gram40_run0 :=
  box11395_12_gram40_run0_eq

private def box11395_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram40_run0 0 0 2 3 (54244349905544) false).map Grid.toRows)
private def box11395_12_gram40_left : Option (Grid 12) := box11395_12_gram40_leftRows.map Grid.ofRows
private theorem box11395_12_gram40_left_eq : splitChild? row11395Orientation.signs box11395_12_gram40_run0 0 0 2 3 (54244349905544) false = box11395_12_gram40_left := by decide +kernel

private def box11395_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_12_gram40_run0 0 0 2 3 (54244349905544) true).map Grid.toRows)
private def box11395_12_gram40_right : Option (Grid 12) := box11395_12_gram40_rightRows.map Grid.ofRows
private theorem box11395_12_gram40_right_eq : splitChild? row11395Orientation.signs box11395_12_gram40_run0 0 0 2 3 (54244349905544) true = box11395_12_gram40_right := by decide +kernel

private def box11395_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram40_left.bind (run row11395Orientation.signs 9 0x32b6b37676856385b27376537253b3626532))).map Grid.toRows)
private def box11395_12_gram41_run0 : Option (Grid 12) := box11395_12_gram41_run0Rows.map Grid.ofRows
private theorem box11395_12_gram41_run0_eq : (box11395_12_gram40_left.bind (run row11395Orientation.signs 9 0x32b6b37676856385b27376537253b3626532)) = box11395_12_gram41_run0 := by decide +kernel

private theorem box11395_12_gram41_run : box11395_12_gram40_left.bind (run row11395Orientation.signs 9 0x32b6b37676856385b27376537253b3626532) = box11395_12_gram41_run0 :=
  box11395_12_gram41_run0_eq

def box11395_12_gram41 : Tree 12 := .close 9 0x32b6b37676856385b27376537253b3626532
private theorem box11395_12_gram41_checked : box11395_12_gram41.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box11395_12_gram41_run (by decide +kernel)

private def box11395_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram40_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_12_gram42_run0 : Option (Grid 12) := box11395_12_gram42_run0Rows.map Grid.ofRows
private theorem box11395_12_gram42_run0_eq : (box11395_12_gram40_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_12_gram42_run0 := by decide +kernel

private theorem box11395_12_gram42_run : box11395_12_gram40_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_12_gram42_run0 :=
  box11395_12_gram42_run0_eq

def box11395_12_gram42 : Tree 12 := .close 3 0x304140212130
private theorem box11395_12_gram42_checked : box11395_12_gram42.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram42_run (by decide +kernel)

def box11395_12_gram40 : Tree 12 := .split 15 0xb27665827621728561838673825382717183814343817683658381636130 2 3 (54244349905544) box11395_12_gram41 box11395_12_gram42
private theorem box11395_12_gram40_checked : box11395_12_gram40.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram40_run box11395_12_gram40_left_eq box11395_12_gram40_right_eq box11395_12_gram41_checked box11395_12_gram42_checked

private def box11395_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram39_right.bind (run row11395Orientation.signs 1 0x8063))).map Grid.toRows)
private def box11395_12_gram43_run0 : Option (Grid 12) := box11395_12_gram43_run0Rows.map Grid.ofRows
private theorem box11395_12_gram43_run0_eq : (box11395_12_gram39_right.bind (run row11395Orientation.signs 1 0x8063)) = box11395_12_gram43_run0 := by decide +kernel

private theorem box11395_12_gram43_run : box11395_12_gram39_right.bind (run row11395Orientation.signs 1 0x8063) = box11395_12_gram43_run0 :=
  box11395_12_gram43_run0_eq

def box11395_12_gram43 : Tree 12 := .close 1 0x8063
private theorem box11395_12_gram43_checked : box11395_12_gram43.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram43_run (by decide +kernel)

def box11395_12_gram39 : Tree 12 := .split 3 0x725360322130 3 6 (173693487255781) box11395_12_gram40 box11395_12_gram43
private theorem box11395_12_gram39_checked : box11395_12_gram39.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box11395_12_gram39_run box11395_12_gram39_left_eq box11395_12_gram39_right_eq box11395_12_gram40_checked box11395_12_gram43_checked

private def box11395_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_12_gram38_right.bind (run row11395Orientation.signs 1 0x7230))).map Grid.toRows)
private def box11395_12_gram44_run0 : Option (Grid 12) := box11395_12_gram44_run0Rows.map Grid.ofRows
private theorem box11395_12_gram44_run0_eq : (box11395_12_gram38_right.bind (run row11395Orientation.signs 1 0x7230)) = box11395_12_gram44_run0 := by decide +kernel

private theorem box11395_12_gram44_run : box11395_12_gram38_right.bind (run row11395Orientation.signs 1 0x7230) = box11395_12_gram44_run0 :=
  box11395_12_gram44_run0_eq

def box11395_12_gram44 : Tree 12 := .close 1 0x7230
private theorem box11395_12_gram44_checked : box11395_12_gram44.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box11395_12_gram44_run (by decide +kernel)

def box11395_12_gram38 : Tree 12 := .split 0 0x0 2 3 (81900538326630) box11395_12_gram39 box11395_12_gram44
private theorem box11395_12_gram38_checked : box11395_12_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram38_run box11395_12_gram38_left_eq box11395_12_gram38_right_eq box11395_12_gram39_checked box11395_12_gram44_checked

def box11395_12_gram24 : Tree 12 := .split 0 0x0 3 6 (138796424582922) box11395_12_gram25 box11395_12_gram38
private theorem box11395_12_gram24_checked : box11395_12_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_12_gram24_run box11395_12_gram24_left_eq box11395_12_gram24_right_eq box11395_12_gram25_checked box11395_12_gram38_checked

def box11395_12_gram0 : Tree 12 := .split 6 0x7081a1844253814363724381 3 6 (69002299237205) box11395_12_gram1 box11395_12_gram24
private theorem box11395_12_gram0_checked : box11395_12_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_12_start = true :=
  Tree.checkToFrom_split_eq box11395_12_gram0_run box11395_12_gram0_left_eq box11395_12_gram0_right_eq box11395_12_gram1_checked box11395_12_gram24_checked

def box11395_12 : CoherenceTree 12 := .box box11395_12_gram0

theorem box11395_12_checked : box11395_12.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11395_12_gram0)
    box11395_12_start_eq box11395_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
