module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17457_10_start : Option (Grid 12) := box17457_10_startRows.map Grid.ofRows
private theorem box17457_10_start_eq : (some (angleStart row17457Pattern row17457Cuts (207482242207841, 207851678114774))) = box17457_10_start := by decide +kernel

private def box17457_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_start.bind (run row17457Orientation.signs 4 0x213032806194b382))).map Grid.toRows)
private def box17457_10_gram0_run0 : Option (Grid 12) := box17457_10_gram0_run0Rows.map Grid.ofRows
private theorem box17457_10_gram0_run0_eq : (box17457_10_start.bind (run row17457Orientation.signs 4 0x213032806194b382)) = box17457_10_gram0_run0 := by decide +kernel

private theorem box17457_10_gram0_run : box17457_10_start.bind (run row17457Orientation.signs 4 0x213032806194b382) = box17457_10_gram0_run0 :=
  box17457_10_gram0_run0_eq

private def box17457_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram0_run0 0 0 3 5 (-112737302433983) false).map Grid.toRows)
private def box17457_10_gram0_left : Option (Grid 12) := box17457_10_gram0_leftRows.map Grid.ofRows
private theorem box17457_10_gram0_left_eq : splitChild? row17457Orientation.signs box17457_10_gram0_run0 0 0 3 5 (-112737302433983) false = box17457_10_gram0_left := by decide +kernel

private def box17457_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram0_run0 0 0 3 5 (-112737302433983) true).map Grid.toRows)
private def box17457_10_gram0_right : Option (Grid 12) := box17457_10_gram0_rightRows.map Grid.ofRows
private theorem box17457_10_gram0_right_eq : splitChild? row17457Orientation.signs box17457_10_gram0_run0 0 0 3 5 (-112737302433983) true = box17457_10_gram0_right := by decide +kernel

private def box17457_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram0_left.bind (run row17457Orientation.signs 32 0xb98598b4b964b983b5839853b54364b2b382b962b241b3212130321053b8b6a7b943b54384b2ba42b642764242b1b241b32121303210437521b49264b2544253b5437352))).map Grid.toRows)
private def box17457_10_gram1_run0 : Option (Grid 12) := box17457_10_gram1_run0Rows.map Grid.ofRows
private theorem box17457_10_gram1_run0_eq : (box17457_10_gram0_left.bind (run row17457Orientation.signs 32 0xb98598b4b964b983b5839853b54364b2b382b962b241b3212130321053b8b6a7b943b54384b2ba42b642764242b1b241b32121303210437521b49264b2544253b5437352)) = box17457_10_gram1_run0 := by decide +kernel

private def box17457_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram1_run0.bind (run row17457Orientation.signs 2 0xb98598b4))).map Grid.toRows)
private def box17457_10_gram1_run32 : Option (Grid 12) := box17457_10_gram1_run32Rows.map Grid.ofRows
private theorem box17457_10_gram1_run32_eq : (box17457_10_gram1_run0.bind (run row17457Orientation.signs 2 0xb98598b4)) = box17457_10_gram1_run32 := by decide +kernel

private theorem box17457_10_gram1_run : box17457_10_gram0_left.bind (run row17457Orientation.signs 34 0xb98598b4b964b983b5839853b54364b2b382b962b241b3212130321053b8b6a7b943b54384b2ba42b642764242b1b241b32121303210437521b49264b2544253b5437352) = box17457_10_gram1_run32 :=
  run_from_eq row17457Orientation.signs 32 2 0xb98598b4b964b983b5839853b54364b2b382b962b241b3212130321053b8b6a7b943b54384b2ba42b642764242b1b241b32121303210437521b49264b2544253b5437352 box17457_10_gram1_run0_eq (box17457_10_gram1_run32_eq)

def box17457_10_gram1 : Tree 12 := .close 34 0xb98598b4b964b983b5839853b54364b2b382b962b241b3212130321053b8b6a7b943b54384b2ba42b642764242b1b241b32121303210437521b49264b2544253b5437352
private theorem box17457_10_gram1_checked : box17457_10_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram1_run (by decide +kernel)

private theorem box17457_10_gram2_run : box17457_10_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_10_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_10_gram0_right

private def box17457_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram0_right 0 0 0 5 (112101953985381) false).map Grid.toRows)
private def box17457_10_gram2_left : Option (Grid 12) := box17457_10_gram2_leftRows.map Grid.ofRows
private theorem box17457_10_gram2_left_eq : splitChild? row17457Orientation.signs box17457_10_gram0_right 0 0 0 5 (112101953985381) false = box17457_10_gram2_left := by decide +kernel

private def box17457_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram0_right 0 0 0 5 (112101953985381) true).map Grid.toRows)
private def box17457_10_gram2_right : Option (Grid 12) := box17457_10_gram2_rightRows.map Grid.ofRows
private theorem box17457_10_gram2_right_eq : splitChild? row17457Orientation.signs box17457_10_gram0_right 0 0 0 5 (112101953985381) true = box17457_10_gram2_right := by decide +kernel

private def box17457_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram2_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_10_gram3_run0 : Option (Grid 12) := box17457_10_gram3_run0Rows.map Grid.ofRows
private theorem box17457_10_gram3_run0_eq : (box17457_10_gram2_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_10_gram3_run0 := by decide +kernel

private theorem box17457_10_gram3_run : box17457_10_gram2_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_10_gram3_run0 :=
  box17457_10_gram3_run0_eq

private def box17457_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram3_run0 0 0 3 5 (-68571510649117) false).map Grid.toRows)
private def box17457_10_gram3_left : Option (Grid 12) := box17457_10_gram3_leftRows.map Grid.ofRows
private theorem box17457_10_gram3_left_eq : splitChild? row17457Orientation.signs box17457_10_gram3_run0 0 0 3 5 (-68571510649117) false = box17457_10_gram3_left := by decide +kernel

private def box17457_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram3_run0 0 0 3 5 (-68571510649117) true).map Grid.toRows)
private def box17457_10_gram3_right : Option (Grid 12) := box17457_10_gram3_rightRows.map Grid.ofRows
private theorem box17457_10_gram3_right_eq : splitChild? row17457Orientation.signs box17457_10_gram3_run0 0 0 3 5 (-68571510649117) true = box17457_10_gram3_right := by decide +kernel

private def box17457_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543))).map Grid.toRows)
private def box17457_10_gram4_run0 : Option (Grid 12) := box17457_10_gram4_run0Rows.map Grid.ofRows
private theorem box17457_10_gram4_run0_eq : (box17457_10_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543)) = box17457_10_gram4_run0 := by decide +kernel

private theorem box17457_10_gram4_run : box17457_10_gram3_left.bind (run row17457Orientation.signs 4 0xba4298534253b543) = box17457_10_gram4_run0 :=
  box17457_10_gram4_run0_eq

private def box17457_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram4_run0 0 0 0 5 (70350067192861) false).map Grid.toRows)
private def box17457_10_gram4_left : Option (Grid 12) := box17457_10_gram4_leftRows.map Grid.ofRows
private theorem box17457_10_gram4_left_eq : splitChild? row17457Orientation.signs box17457_10_gram4_run0 0 0 0 5 (70350067192861) false = box17457_10_gram4_left := by decide +kernel

private def box17457_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram4_run0 0 0 0 5 (70350067192861) true).map Grid.toRows)
private def box17457_10_gram4_right : Option (Grid 12) := box17457_10_gram4_rightRows.map Grid.ofRows
private theorem box17457_10_gram4_right_eq : splitChild? row17457Orientation.signs box17457_10_gram4_run0 0 0 0 5 (70350067192861) true = box17457_10_gram4_right := by decide +kernel

private def box17457_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram4_left.bind (run row17457Orientation.signs 19 0x92767695978597659265756287b1975071505130762075206520706250627052605265907650))).map Grid.toRows)
private def box17457_10_gram5_run0 : Option (Grid 12) := box17457_10_gram5_run0Rows.map Grid.ofRows
private theorem box17457_10_gram5_run0_eq : (box17457_10_gram4_left.bind (run row17457Orientation.signs 19 0x92767695978597659265756287b1975071505130762075206520706250627052605265907650)) = box17457_10_gram5_run0 := by decide +kernel

private theorem box17457_10_gram5_run : box17457_10_gram4_left.bind (run row17457Orientation.signs 19 0x92767695978597659265756287b1975071505130762075206520706250627052605265907650) = box17457_10_gram5_run0 :=
  box17457_10_gram5_run0_eq

def box17457_10_gram5 : Tree 12 := .close 19 0x92767695978597659265756287b1975071505130762075206520706250627052605265907650
private theorem box17457_10_gram5_checked : box17457_10_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram5_run (by decide +kernel)

private theorem box17457_10_gram6_run : box17457_10_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_10_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_10_gram4_right

private def box17457_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram4_right 0 0 3 5 (-90654406541550) false).map Grid.toRows)
private def box17457_10_gram6_left : Option (Grid 12) := box17457_10_gram6_leftRows.map Grid.ofRows
private theorem box17457_10_gram6_left_eq : splitChild? row17457Orientation.signs box17457_10_gram4_right 0 0 3 5 (-90654406541550) false = box17457_10_gram6_left := by decide +kernel

private def box17457_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram4_right 0 0 3 5 (-90654406541550) true).map Grid.toRows)
private def box17457_10_gram6_right : Option (Grid 12) := box17457_10_gram6_rightRows.map Grid.ofRows
private theorem box17457_10_gram6_right_eq : splitChild? row17457Orientation.signs box17457_10_gram4_right 0 0 3 5 (-90654406541550) true = box17457_10_gram6_right := by decide +kernel

private def box17457_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram6_left.bind (run row17457Orientation.signs 11 0x40314310ba4240314310b98598534253405340314350))).map Grid.toRows)
private def box17457_10_gram7_run0 : Option (Grid 12) := box17457_10_gram7_run0Rows.map Grid.ofRows
private theorem box17457_10_gram7_run0_eq : (box17457_10_gram6_left.bind (run row17457Orientation.signs 11 0x40314310ba4240314310b98598534253405340314350)) = box17457_10_gram7_run0 := by decide +kernel

private theorem box17457_10_gram7_run : box17457_10_gram6_left.bind (run row17457Orientation.signs 11 0x40314310ba4240314310b98598534253405340314350) = box17457_10_gram7_run0 :=
  box17457_10_gram7_run0_eq

private def box17457_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram7_run0 0 0 0 5 (91226010589121) false).map Grid.toRows)
private def box17457_10_gram7_left : Option (Grid 12) := box17457_10_gram7_leftRows.map Grid.ofRows
private theorem box17457_10_gram7_left_eq : splitChild? row17457Orientation.signs box17457_10_gram7_run0 0 0 0 5 (91226010589121) false = box17457_10_gram7_left := by decide +kernel

private def box17457_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram7_run0 0 0 0 5 (91226010589121) true).map Grid.toRows)
private def box17457_10_gram7_right : Option (Grid 12) := box17457_10_gram7_rightRows.map Grid.ofRows
private theorem box17457_10_gram7_right_eq : splitChild? row17457Orientation.signs box17457_10_gram7_run0 0 0 0 5 (91226010589121) true = box17457_10_gram7_right := by decide +kernel

private def box17457_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram7_left.bind (run row17457Orientation.signs 16 0xb6a78695b943b6428091b9817650425061506520b05491437052605265905130))).map Grid.toRows)
private def box17457_10_gram8_run0 : Option (Grid 12) := box17457_10_gram8_run0Rows.map Grid.ofRows
private theorem box17457_10_gram8_run0_eq : (box17457_10_gram7_left.bind (run row17457Orientation.signs 16 0xb6a78695b943b6428091b9817650425061506520b05491437052605265905130)) = box17457_10_gram8_run0 := by decide +kernel

private theorem box17457_10_gram8_run : box17457_10_gram7_left.bind (run row17457Orientation.signs 16 0xb6a78695b943b6428091b9817650425061506520b05491437052605265905130) = box17457_10_gram8_run0 :=
  box17457_10_gram8_run0_eq

private def box17457_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram8_run0 0 0 3 5 (-101695854487767) false).map Grid.toRows)
private def box17457_10_gram8_left : Option (Grid 12) := box17457_10_gram8_leftRows.map Grid.ofRows
private theorem box17457_10_gram8_left_eq : splitChild? row17457Orientation.signs box17457_10_gram8_run0 0 0 3 5 (-101695854487767) false = box17457_10_gram8_left := by decide +kernel

private def box17457_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram8_run0 0 0 3 5 (-101695854487767) true).map Grid.toRows)
private def box17457_10_gram8_right : Option (Grid 12) := box17457_10_gram8_rightRows.map Grid.ofRows
private theorem box17457_10_gram8_right_eq : splitChild? row17457Orientation.signs box17457_10_gram8_run0 0 0 3 5 (-101695854487767) true = box17457_10_gram8_right := by decide +kernel

private def box17457_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram8_left.bind (run row17457Orientation.signs 10 0x80b6b0868695b054985380534053b54340314350))).map Grid.toRows)
private def box17457_10_gram9_run0 : Option (Grid 12) := box17457_10_gram9_run0Rows.map Grid.ofRows
private theorem box17457_10_gram9_run0_eq : (box17457_10_gram8_left.bind (run row17457Orientation.signs 10 0x80b6b0868695b054985380534053b54340314350)) = box17457_10_gram9_run0 := by decide +kernel

private theorem box17457_10_gram9_run : box17457_10_gram8_left.bind (run row17457Orientation.signs 10 0x80b6b0868695b054985380534053b54340314350) = box17457_10_gram9_run0 :=
  box17457_10_gram9_run0_eq

def box17457_10_gram9 : Tree 12 := .close 10 0x80b6b0868695b054985380534053b54340314350
private theorem box17457_10_gram9_checked : box17457_10_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram9_run (by decide +kernel)

private def box17457_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram8_right.bind (run row17457Orientation.signs 18 0x90868695986586b1b681b69086906590b680813061b88695908398538053618221505130))).map Grid.toRows)
private def box17457_10_gram10_run0 : Option (Grid 12) := box17457_10_gram10_run0Rows.map Grid.ofRows
private theorem box17457_10_gram10_run0_eq : (box17457_10_gram8_right.bind (run row17457Orientation.signs 18 0x90868695986586b1b681b69086906590b680813061b88695908398538053618221505130)) = box17457_10_gram10_run0 := by decide +kernel

private theorem box17457_10_gram10_run : box17457_10_gram8_right.bind (run row17457Orientation.signs 18 0x90868695986586b1b681b69086906590b680813061b88695908398538053618221505130) = box17457_10_gram10_run0 :=
  box17457_10_gram10_run0_eq

def box17457_10_gram10 : Tree 12 := .close 18 0x90868695986586b1b681b69086906590b680813061b88695908398538053618221505130
private theorem box17457_10_gram10_checked : box17457_10_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box17457_10_gram10_run (by decide +kernel)

def box17457_10_gram8 : Tree 12 := .split 16 0xb6a78695b943b6428091b9817650425061506520b05491437052605265905130 3 5 (-101695854487767) box17457_10_gram9 box17457_10_gram10
private theorem box17457_10_gram8_checked : box17457_10_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box17457_10_gram8_run box17457_10_gram8_left_eq box17457_10_gram8_right_eq box17457_10_gram9_checked box17457_10_gram10_checked

private def box17457_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram7_right.bind (run row17457Orientation.signs 32 0xa096a9b494539043b962ba51b241a0414031b69053409240514021404310b6a7b9859485a154b054849384534053b94390434052b64276428432b581b541324140314350425021505130))).map Grid.toRows)
private def box17457_10_gram11_run0 : Option (Grid 12) := box17457_10_gram11_run0Rows.map Grid.ofRows
private theorem box17457_10_gram11_run0_eq : (box17457_10_gram7_right.bind (run row17457Orientation.signs 32 0xa096a9b494539043b962ba51b241a0414031b69053409240514021404310b6a7b9859485a154b054849384534053b94390434052b64276428432b581b541324140314350425021505130)) = box17457_10_gram11_run0 := by decide +kernel

private def box17457_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram11_run0.bind (run row17457Orientation.signs 5 0xa096a9b494539043b962))).map Grid.toRows)
private def box17457_10_gram11_run32 : Option (Grid 12) := box17457_10_gram11_run32Rows.map Grid.ofRows
private theorem box17457_10_gram11_run32_eq : (box17457_10_gram11_run0.bind (run row17457Orientation.signs 5 0xa096a9b494539043b962)) = box17457_10_gram11_run32 := by decide +kernel

private theorem box17457_10_gram11_run : box17457_10_gram7_right.bind (run row17457Orientation.signs 37 0xa096a9b494539043b962ba51b241a0414031b69053409240514021404310b6a7b9859485a154b054849384534053b94390434052b64276428432b581b541324140314350425021505130) = box17457_10_gram11_run32 :=
  run_from_eq row17457Orientation.signs 32 5 0xa096a9b494539043b962ba51b241a0414031b69053409240514021404310b6a7b9859485a154b054849384534053b94390434052b64276428432b581b541324140314350425021505130 box17457_10_gram11_run0_eq (box17457_10_gram11_run32_eq)

def box17457_10_gram11 : Tree 12 := .close 37 0xa096a9b494539043b962ba51b241a0414031b69053409240514021404310b6a7b9859485a154b054849384534053b94390434052b64276428432b581b541324140314350425021505130
private theorem box17457_10_gram11_checked : box17457_10_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_10_gram11_run (by decide +kernel)

def box17457_10_gram7 : Tree 12 := .split 11 0x40314310ba4240314310b98598534253405340314350 0 5 (91226010589121) box17457_10_gram8 box17457_10_gram11
private theorem box17457_10_gram7_checked : box17457_10_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_10_gram7_run box17457_10_gram7_left_eq box17457_10_gram7_right_eq box17457_10_gram8_checked box17457_10_gram11_checked

private def box17457_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram6_right.bind (run row17457Orientation.signs 1 0x9853))).map Grid.toRows)
private def box17457_10_gram12_run0 : Option (Grid 12) := box17457_10_gram12_run0Rows.map Grid.ofRows
private theorem box17457_10_gram12_run0_eq : (box17457_10_gram6_right.bind (run row17457Orientation.signs 1 0x9853)) = box17457_10_gram12_run0 := by decide +kernel

private theorem box17457_10_gram12_run : box17457_10_gram6_right.bind (run row17457Orientation.signs 1 0x9853) = box17457_10_gram12_run0 :=
  box17457_10_gram12_run0_eq

private def box17457_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram12_run0 0 0 0 5 (91226010589121) false).map Grid.toRows)
private def box17457_10_gram12_left : Option (Grid 12) := box17457_10_gram12_leftRows.map Grid.ofRows
private theorem box17457_10_gram12_left_eq : splitChild? row17457Orientation.signs box17457_10_gram12_run0 0 0 0 5 (91226010589121) false = box17457_10_gram12_left := by decide +kernel

private def box17457_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram12_run0 0 0 0 5 (91226010589121) true).map Grid.toRows)
private def box17457_10_gram12_right : Option (Grid 12) := box17457_10_gram12_rightRows.map Grid.ofRows
private theorem box17457_10_gram12_right_eq : splitChild? row17457Orientation.signs box17457_10_gram12_run0 0 0 0 5 (91226010589121) true = box17457_10_gram12_right := by decide +kernel

private def box17457_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram12_left.bind (run row17457Orientation.signs 32 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b29762876275627062803240314321402176504250213065203210b28786959265706587626052403143216590765043509250425032502130321086959053403165904350215051306520))).map Grid.toRows)
private def box17457_10_gram13_run0 : Option (Grid 12) := box17457_10_gram13_run0Rows.map Grid.ofRows
private theorem box17457_10_gram13_run0_eq : (box17457_10_gram12_left.bind (run row17457Orientation.signs 32 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b29762876275627062803240314321402176504250213065203210b28786959265706587626052403143216590765043509250425032502130321086959053403165904350215051306520)) = box17457_10_gram13_run0 := by decide +kernel

private def box17457_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram13_run0.bind (run row17457Orientation.signs 32 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b297628762756270628032))).map Grid.toRows)
private def box17457_10_gram13_run32 : Option (Grid 12) := box17457_10_gram13_run32Rows.map Grid.ofRows
private theorem box17457_10_gram13_run32_eq : (box17457_10_gram13_run0.bind (run row17457Orientation.signs 32 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b297628762756270628032)) = box17457_10_gram13_run32 := by decide +kernel

private def box17457_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram13_run32.bind (run row17457Orientation.signs 28 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075))).map Grid.toRows)
private def box17457_10_gram13_run64 : Option (Grid 12) := box17457_10_gram13_run64Rows.map Grid.ofRows
private theorem box17457_10_gram13_run64_eq : (box17457_10_gram13_run32.bind (run row17457Orientation.signs 28 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075)) = box17457_10_gram13_run64 := by decide +kernel

private theorem box17457_10_gram13_run : box17457_10_gram12_left.bind (run row17457Orientation.signs 92 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b29762876275627062803240314321402176504250213065203210b28786959265706587626052403143216590765043509250425032502130321086959053403165904350215051306520) = box17457_10_gram13_run64 :=
  run_from_eq row17457Orientation.signs 32 60 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b29762876275627062803240314321402176504250213065203210b28786959265706587626052403143216590765043509250425032502130321086959053403165904350215051306520 box17457_10_gram13_run0_eq (run_from_eq row17457Orientation.signs 32 28 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b297628762756270628032 box17457_10_gram13_run32_eq (box17457_10_gram13_run64_eq))

def box17457_10_gram13 : Tree 12 := .close 92 0x9875756287b17150512076a8a8b786a7819797a6ba85a9858762756287b1b571a960a860715021305120321071b876a8a8b787959785a075ba7491438672976275627432803287b173214321a8609750765042507150213073205120321086958295a975a875a075a094925387b29762876275627062803240314321402176504250213065203210b28786959265706587626052403143216590765043509250425032502130321086959053403165904350215051306520
private theorem box17457_10_gram13_checked : box17457_10_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram13_run (by decide +kernel)

private def box17457_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram12_right.bind (run row17457Orientation.signs 7 0x4031765043104053403165904350))).map Grid.toRows)
private def box17457_10_gram14_run0 : Option (Grid 12) := box17457_10_gram14_run0Rows.map Grid.ofRows
private theorem box17457_10_gram14_run0_eq : (box17457_10_gram12_right.bind (run row17457Orientation.signs 7 0x4031765043104053403165904350)) = box17457_10_gram14_run0 := by decide +kernel

private theorem box17457_10_gram14_run : box17457_10_gram12_right.bind (run row17457Orientation.signs 7 0x4031765043104053403165904350) = box17457_10_gram14_run0 :=
  box17457_10_gram14_run0_eq

private def box17457_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram14_run0 0 0 3 5 (-79612958595334) false).map Grid.toRows)
private def box17457_10_gram14_left : Option (Grid 12) := box17457_10_gram14_leftRows.map Grid.ofRows
private theorem box17457_10_gram14_left_eq : splitChild? row17457Orientation.signs box17457_10_gram14_run0 0 0 3 5 (-79612958595334) false = box17457_10_gram14_left := by decide +kernel

private def box17457_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram14_run0 0 0 3 5 (-79612958595334) true).map Grid.toRows)
private def box17457_10_gram14_right : Option (Grid 12) := box17457_10_gram14_rightRows.map Grid.ofRows
private theorem box17457_10_gram14_right_eq : splitChild? row17457Orientation.signs box17457_10_gram14_run0 0 0 3 5 (-79612958595334) true = box17457_10_gram14_right := by decide +kernel

private def box17457_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram14_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a49253ba90a96032409485a975b094845390439762b981a041403143109485a0948193945384539253914392814031849091804250215032404310b985a154b054985342538053405391434031435042505130))).map Grid.toRows)
private def box17457_10_gram15_run0 : Option (Grid 12) := box17457_10_gram15_run0Rows.map Grid.ofRows
private theorem box17457_10_gram15_run0_eq : (box17457_10_gram14_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a49253ba90a96032409485a975b094845390439762b981a041403143109485a0948193945384539253914392814031849091804250215032404310b985a154b054985342538053405391434031435042505130)) = box17457_10_gram15_run0 := by decide +kernel

private def box17457_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram15_run0.bind (run row17457Orientation.signs 13 0x72a6a296a9b4b9a49253ba90a96032409485a975b09484539043))).map Grid.toRows)
private def box17457_10_gram15_run32 : Option (Grid 12) := box17457_10_gram15_run32Rows.map Grid.ofRows
private theorem box17457_10_gram15_run32_eq : (box17457_10_gram15_run0.bind (run row17457Orientation.signs 13 0x72a6a296a9b4b9a49253ba90a96032409485a975b09484539043)) = box17457_10_gram15_run32 := by decide +kernel

private theorem box17457_10_gram15_run : box17457_10_gram14_left.bind (run row17457Orientation.signs 45 0x72a6a296a9b4b9a49253ba90a96032409485a975b094845390439762b981a041403143109485a0948193945384539253914392814031849091804250215032404310b985a154b054985342538053405391434031435042505130) = box17457_10_gram15_run32 :=
  run_from_eq row17457Orientation.signs 32 13 0x72a6a296a9b4b9a49253ba90a96032409485a975b094845390439762b981a041403143109485a0948193945384539253914392814031849091804250215032404310b985a154b054985342538053405391434031435042505130 box17457_10_gram15_run0_eq (box17457_10_gram15_run32_eq)

def box17457_10_gram15 : Tree 12 := .close 45 0x72a6a296a9b4b9a49253ba90a96032409485a975b094845390439762b981a041403143109485a0948193945384539253914392814031849091804250215032404310b985a154b054985342538053405391434031435042505130
private theorem box17457_10_gram15_checked : box17457_10_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram15_run (by decide +kernel)

private def box17457_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram14_right.bind (run row17457Orientation.signs 15 0x32408091b981403186909180425043108695b98598538053914340314310))).map Grid.toRows)
private def box17457_10_gram16_run0 : Option (Grid 12) := box17457_10_gram16_run0Rows.map Grid.ofRows
private theorem box17457_10_gram16_run0_eq : (box17457_10_gram14_right.bind (run row17457Orientation.signs 15 0x32408091b981403186909180425043108695b98598538053914340314310)) = box17457_10_gram16_run0 := by decide +kernel

private theorem box17457_10_gram16_run : box17457_10_gram14_right.bind (run row17457Orientation.signs 15 0x32408091b981403186909180425043108695b98598538053914340314310) = box17457_10_gram16_run0 :=
  box17457_10_gram16_run0_eq

private def box17457_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram16_run0 0 0 0 5 (101663982287251) false).map Grid.toRows)
private def box17457_10_gram16_left : Option (Grid 12) := box17457_10_gram16_leftRows.map Grid.ofRows
private theorem box17457_10_gram16_left_eq : splitChild? row17457Orientation.signs box17457_10_gram16_run0 0 0 0 5 (101663982287251) false = box17457_10_gram16_left := by decide +kernel

private def box17457_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram16_run0 0 0 0 5 (101663982287251) true).map Grid.toRows)
private def box17457_10_gram16_right : Option (Grid 12) := box17457_10_gram16_rightRows.map Grid.ofRows
private theorem box17457_10_gram16_right_eq : splitChild? row17457Orientation.signs box17457_10_gram16_run0 0 0 0 5 (101663982287251) true = box17457_10_gram16_right := by decide +kernel

private def box17457_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram16_left.bind (run row17457Orientation.signs 14 0x82b78762b28186907650813021308295925390538053924365903250))).map Grid.toRows)
private def box17457_10_gram17_run0 : Option (Grid 12) := box17457_10_gram17_run0Rows.map Grid.ofRows
private theorem box17457_10_gram17_run0_eq : (box17457_10_gram16_left.bind (run row17457Orientation.signs 14 0x82b78762b28186907650813021308295925390538053924365903250)) = box17457_10_gram17_run0 := by decide +kernel

private theorem box17457_10_gram17_run : box17457_10_gram16_left.bind (run row17457Orientation.signs 14 0x82b78762b28186907650813021308295925390538053924365903250) = box17457_10_gram17_run0 :=
  box17457_10_gram17_run0_eq

def box17457_10_gram17 : Tree 12 := .close 14 0x82b78762b28186907650813021308295925390538053924365903250
private theorem box17457_10_gram17_checked : box17457_10_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram17_run (by decide +kernel)

private def box17457_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram16_right.bind (run row17457Orientation.signs 32 0x876287b176507150712082b7706587b28762605286b1b681b281869065906190b68091808130b6a7b2878295b094b0549253905380534053924391439043b64240314321765042503250615021505130))).map Grid.toRows)
private def box17457_10_gram18_run0 : Option (Grid 12) := box17457_10_gram18_run0Rows.map Grid.ofRows
private theorem box17457_10_gram18_run0_eq : (box17457_10_gram16_right.bind (run row17457Orientation.signs 32 0x876287b176507150712082b7706587b28762605286b1b681b281869065906190b68091808130b6a7b2878295b094b0549253905380534053924391439043b64240314321765042503250615021505130)) = box17457_10_gram18_run0 := by decide +kernel

private def box17457_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram18_run0.bind (run row17457Orientation.signs 8 0x876287b176507150712082b7706587b2))).map Grid.toRows)
private def box17457_10_gram18_run32 : Option (Grid 12) := box17457_10_gram18_run32Rows.map Grid.ofRows
private theorem box17457_10_gram18_run32_eq : (box17457_10_gram18_run0.bind (run row17457Orientation.signs 8 0x876287b176507150712082b7706587b2)) = box17457_10_gram18_run32 := by decide +kernel

private theorem box17457_10_gram18_run : box17457_10_gram16_right.bind (run row17457Orientation.signs 40 0x876287b176507150712082b7706587b28762605286b1b681b281869065906190b68091808130b6a7b2878295b094b0549253905380534053924391439043b64240314321765042503250615021505130) = box17457_10_gram18_run32 :=
  run_from_eq row17457Orientation.signs 32 8 0x876287b176507150712082b7706587b28762605286b1b681b281869065906190b68091808130b6a7b2878295b094b0549253905380534053924391439043b64240314321765042503250615021505130 box17457_10_gram18_run0_eq (box17457_10_gram18_run32_eq)

def box17457_10_gram18 : Tree 12 := .close 40 0x876287b176507150712082b7706587b28762605286b1b681b281869065906190b68091808130b6a7b2878295b094b0549253905380534053924391439043b64240314321765042503250615021505130
private theorem box17457_10_gram18_checked : box17457_10_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_10_gram18_run (by decide +kernel)

def box17457_10_gram16 : Tree 12 := .split 15 0x32408091b981403186909180425043108695b98598538053914340314310 0 5 (101663982287251) box17457_10_gram17 box17457_10_gram18
private theorem box17457_10_gram16_checked : box17457_10_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box17457_10_gram16_run box17457_10_gram16_left_eq box17457_10_gram16_right_eq box17457_10_gram17_checked box17457_10_gram18_checked

def box17457_10_gram14 : Tree 12 := .split 7 0x4031765043104053403165904350 3 5 (-79612958595334) box17457_10_gram15 box17457_10_gram16
private theorem box17457_10_gram14_checked : box17457_10_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box17457_10_gram14_run box17457_10_gram14_left_eq box17457_10_gram14_right_eq box17457_10_gram15_checked box17457_10_gram16_checked

def box17457_10_gram12 : Tree 12 := .split 1 0x9853 0 5 (91226010589121) box17457_10_gram13 box17457_10_gram14
private theorem box17457_10_gram12_checked : box17457_10_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_10_gram12_run box17457_10_gram12_left_eq box17457_10_gram12_right_eq box17457_10_gram13_checked box17457_10_gram14_checked

def box17457_10_gram6 : Tree 12 := .split 0 0x0 3 5 (-90654406541550) box17457_10_gram7 box17457_10_gram12
private theorem box17457_10_gram6_checked : box17457_10_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_10_gram6_run box17457_10_gram6_left_eq box17457_10_gram6_right_eq box17457_10_gram7_checked box17457_10_gram12_checked

def box17457_10_gram4 : Tree 12 := .split 4 0xba4298534253b543 0 5 (70350067192861) box17457_10_gram5 box17457_10_gram6
private theorem box17457_10_gram4_checked : box17457_10_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_10_gram4_run box17457_10_gram4_left_eq box17457_10_gram4_right_eq box17457_10_gram5_checked box17457_10_gram6_checked

private def box17457_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram3_right.bind (run row17457Orientation.signs 4 0x5398985353989853))).map Grid.toRows)
private def box17457_10_gram19_run0 : Option (Grid 12) := box17457_10_gram19_run0Rows.map Grid.ofRows
private theorem box17457_10_gram19_run0_eq : (box17457_10_gram3_right.bind (run row17457Orientation.signs 4 0x5398985353989853)) = box17457_10_gram19_run0 := by decide +kernel

private theorem box17457_10_gram19_run : box17457_10_gram3_right.bind (run row17457Orientation.signs 4 0x5398985353989853) = box17457_10_gram19_run0 :=
  box17457_10_gram19_run0_eq

def box17457_10_gram19 : Tree 12 := .close 4 0x5398985353989853
private theorem box17457_10_gram19_checked : box17457_10_gram19.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_10_gram19_run (by decide +kernel)

def box17457_10_gram3 : Tree 12 := .split 1 0x7052 3 5 (-68571510649117) box17457_10_gram4 box17457_10_gram19
private theorem box17457_10_gram3_checked : box17457_10_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_10_gram3_run box17457_10_gram3_left_eq box17457_10_gram3_right_eq box17457_10_gram4_checked box17457_10_gram19_checked

private def box17457_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram2_right.bind (run row17457Orientation.signs 13 0x5082809140314310914340314310403143104031431040314095))).map Grid.toRows)
private def box17457_10_gram20_run0 : Option (Grid 12) := box17457_10_gram20_run0Rows.map Grid.ofRows
private theorem box17457_10_gram20_run0_eq : (box17457_10_gram2_right.bind (run row17457Orientation.signs 13 0x5082809140314310914340314310403143104031431040314095)) = box17457_10_gram20_run0 := by decide +kernel

private theorem box17457_10_gram20_run : box17457_10_gram2_right.bind (run row17457Orientation.signs 13 0x5082809140314310914340314310403143104031431040314095) = box17457_10_gram20_run0 :=
  box17457_10_gram20_run0_eq

private def box17457_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram20_run0 0 0 3 5 (-68571510649117) false).map Grid.toRows)
private def box17457_10_gram20_left : Option (Grid 12) := box17457_10_gram20_leftRows.map Grid.ofRows
private theorem box17457_10_gram20_left_eq : splitChild? row17457Orientation.signs box17457_10_gram20_run0 0 0 3 5 (-68571510649117) false = box17457_10_gram20_left := by decide +kernel

private def box17457_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_10_gram20_run0 0 0 3 5 (-68571510649117) true).map Grid.toRows)
private def box17457_10_gram20_right : Option (Grid 12) := box17457_10_gram20_rightRows.map Grid.ofRows
private theorem box17457_10_gram20_right_eq : splitChild? row17457Orientation.signs box17457_10_gram20_run0 0 0 3 5 (-68571510649117) true = box17457_10_gram20_right := by decide +kernel

private def box17457_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram20_left.bind (run row17457Orientation.signs 32 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853945384538053904350438091b081a04140314250534091404310a154b0548493914390435043809140315130431050949853425380534053b543914340314350))).map Grid.toRows)
private def box17457_10_gram21_run0 : Option (Grid 12) := box17457_10_gram21_run0Rows.map Grid.ofRows
private theorem box17457_10_gram21_run0_eq : (box17457_10_gram20_left.bind (run row17457Orientation.signs 32 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853945384538053904350438091b081a04140314250534091404310a154b0548493914390435043809140315130431050949853425380534053b543914340314350)) = box17457_10_gram21_run0 := by decide +kernel

private def box17457_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram21_run0.bind (run row17457Orientation.signs 29 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853))).map Grid.toRows)
private def box17457_10_gram21_run32 : Option (Grid 12) := box17457_10_gram21_run32Rows.map Grid.ofRows
private theorem box17457_10_gram21_run32_eq : (box17457_10_gram21_run0.bind (run row17457Orientation.signs 29 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853)) = box17457_10_gram21_run32 := by decide +kernel

private theorem box17457_10_gram21_run : box17457_10_gram20_left.bind (run row17457Orientation.signs 61 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853945384538053904350438091b081a04140314250534091404310a154b0548493914390435043809140315130431050949853425380534053b543914340314350) = box17457_10_gram21_run32 :=
  run_from_eq row17457Orientation.signs 32 29 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853945384538053904350438091b081a04140314250534091404310a154b0548493914390435043809140315130431050949853425380534053b543914340314350 box17457_10_gram21_run0_eq (box17457_10_gram21_run32_eq)

def box17457_10_gram21 : Tree 12 := .close 61 0xa540a520a296a096a985a8b4a094945384539253904350434031ba90a890b980a960a9509450a8405340924032404310b9859485a094b0549853945384538053904350438091b081a04140314250534091404310a154b0548493914390435043809140315130431050949853425380534053b543914340314350
private theorem box17457_10_gram21_checked : box17457_10_gram21.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box17457_10_gram21_run (by decide +kernel)

private def box17457_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_10_gram20_right.bind (run row17457Orientation.signs 4 0x5398985353989853))).map Grid.toRows)
private def box17457_10_gram22_run0 : Option (Grid 12) := box17457_10_gram22_run0Rows.map Grid.ofRows
private theorem box17457_10_gram22_run0_eq : (box17457_10_gram20_right.bind (run row17457Orientation.signs 4 0x5398985353989853)) = box17457_10_gram22_run0 := by decide +kernel

private theorem box17457_10_gram22_run : box17457_10_gram20_right.bind (run row17457Orientation.signs 4 0x5398985353989853) = box17457_10_gram22_run0 :=
  box17457_10_gram22_run0_eq

def box17457_10_gram22 : Tree 12 := .close 4 0x5398985353989853
private theorem box17457_10_gram22_checked : box17457_10_gram22.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box17457_10_gram22_run (by decide +kernel)

def box17457_10_gram20 : Tree 12 := .split 13 0x5082809140314310914340314310403143104031431040314095 3 5 (-68571510649117) box17457_10_gram21 box17457_10_gram22
private theorem box17457_10_gram20_checked : box17457_10_gram20.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_10_gram20_run box17457_10_gram20_left_eq box17457_10_gram20_right_eq box17457_10_gram21_checked box17457_10_gram22_checked

def box17457_10_gram2 : Tree 12 := .split 0 0x0 0 5 (112101953985381) box17457_10_gram3 box17457_10_gram20
private theorem box17457_10_gram2_checked : box17457_10_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_10_gram2_run box17457_10_gram2_left_eq box17457_10_gram2_right_eq box17457_10_gram3_checked box17457_10_gram20_checked

def box17457_10_gram0 : Tree 12 := .split 4 0x213032806194b382 3 5 (-112737302433983) box17457_10_gram1 box17457_10_gram2
private theorem box17457_10_gram0_checked : box17457_10_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_10_start = true :=
  Tree.checkToFrom_split_eq box17457_10_gram0_run box17457_10_gram0_left_eq box17457_10_gram0_right_eq box17457_10_gram1_checked box17457_10_gram2_checked

def box17457_10 : CoherenceTree 12 := .box box17457_10_gram0

theorem box17457_10_checked : box17457_10.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17457_10_gram0)
    box17457_10_start_eq box17457_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
