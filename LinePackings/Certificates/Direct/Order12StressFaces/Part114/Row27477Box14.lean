module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27477_14_start : Option (Grid 12) := box27477_14_startRows.map Grid.ofRows
private theorem box27477_14_start_eq : (some (angleStart row27477Pattern row27477Cuts (208959985835573, 209329421742506))) = box27477_14_start := by decide +kernel

private def box27477_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_start.bind (run row27477Orientation.signs 32 0x5061609496506094506195419650609454734361954165216321602150219650321021659573547354614361506195416321602173526352615260525461526150616521502163203210216554736152605252616521439021509140))).map Grid.toRows)
private def box27477_14_gram0_run0 : Option (Grid 12) := box27477_14_gram0_run0Rows.map Grid.ofRows
private theorem box27477_14_gram0_run0_eq : (box27477_14_start.bind (run row27477Orientation.signs 32 0x5061609496506094506195419650609454734361954165216321602150219650321021659573547354614361506195416321602173526352615260525461526150616521502163203210216554736152605252616521439021509140)) = box27477_14_gram0_run0 := by decide +kernel

private def box27477_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram0_run0.bind (run row27477Orientation.signs 14 0x50616094965060945061954196506094547343619541652163216021))).map Grid.toRows)
private def box27477_14_gram0_run32 : Option (Grid 12) := box27477_14_gram0_run32Rows.map Grid.ofRows
private theorem box27477_14_gram0_run32_eq : (box27477_14_gram0_run0.bind (run row27477Orientation.signs 14 0x50616094965060945061954196506094547343619541652163216021)) = box27477_14_gram0_run32 := by decide +kernel

private theorem box27477_14_gram0_run : box27477_14_start.bind (run row27477Orientation.signs 46 0x5061609496506094506195419650609454734361954165216321602150219650321021659573547354614361506195416321602173526352615260525461526150616521502163203210216554736152605252616521439021509140) = box27477_14_gram0_run32 :=
  run_from_eq row27477Orientation.signs 32 14 0x5061609496506094506195419650609454734361954165216321602150219650321021659573547354614361506195416321602173526352615260525461526150616521502163203210216554736152605252616521439021509140 box27477_14_gram0_run0_eq (box27477_14_gram0_run32_eq)

private def box27477_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram0_run32 0 0 0 7 (84880314932240) false).map Grid.toRows)
private def box27477_14_gram0_left : Option (Grid 12) := box27477_14_gram0_leftRows.map Grid.ofRows
private theorem box27477_14_gram0_left_eq : splitChild? row27477Orientation.signs box27477_14_gram0_run32 0 0 0 7 (84880314932240) false = box27477_14_gram0_left := by decide +kernel

private def box27477_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram0_run32 0 0 0 7 (84880314932240) true).map Grid.toRows)
private def box27477_14_gram0_right : Option (Grid 12) := box27477_14_gram0_rightRows.map Grid.ofRows
private theorem box27477_14_gram0_right_eq : splitChild? row27477Orientation.signs box27477_14_gram0_run32 0 0 0 7 (84880314932240) true = box27477_14_gram0_right := by decide +kernel

private theorem box27477_14_gram1_run : box27477_14_gram0_left.bind (run row27477Orientation.signs 0 0x0) = box27477_14_gram0_left :=
  run_from_zero row27477Orientation.signs 0 box27477_14_gram0_left

private def box27477_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram0_left 0 0 1 7 (-114514541966749) false).map Grid.toRows)
private def box27477_14_gram1_left : Option (Grid 12) := box27477_14_gram1_leftRows.map Grid.ofRows
private theorem box27477_14_gram1_left_eq : splitChild? row27477Orientation.signs box27477_14_gram0_left 0 0 1 7 (-114514541966749) false = box27477_14_gram1_left := by decide +kernel

private def box27477_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram0_left 0 0 1 7 (-114514541966749) true).map Grid.toRows)
private def box27477_14_gram1_right : Option (Grid 12) := box27477_14_gram1_rightRows.map Grid.ofRows
private theorem box27477_14_gram1_right_eq : splitChild? row27477Orientation.signs box27477_14_gram0_left 0 0 1 7 (-114514541966749) true = box27477_14_gram1_right := by decide +kernel

private def box27477_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram1_left.bind (run row27477Orientation.signs 7 0x7653954153219173327176217321))).map Grid.toRows)
private def box27477_14_gram2_run0 : Option (Grid 12) := box27477_14_gram2_run0Rows.map Grid.ofRows
private theorem box27477_14_gram2_run0_eq : (box27477_14_gram1_left.bind (run row27477Orientation.signs 7 0x7653954153219173327176217321)) = box27477_14_gram2_run0 := by decide +kernel

private theorem box27477_14_gram2_run : box27477_14_gram1_left.bind (run row27477Orientation.signs 7 0x7653954153219173327176217321) = box27477_14_gram2_run0 :=
  box27477_14_gram2_run0_eq

private def box27477_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram2_run0 0 0 0 7 (56829338595475) false).map Grid.toRows)
private def box27477_14_gram2_left : Option (Grid 12) := box27477_14_gram2_leftRows.map Grid.ofRows
private theorem box27477_14_gram2_left_eq : splitChild? row27477Orientation.signs box27477_14_gram2_run0 0 0 0 7 (56829338595475) false = box27477_14_gram2_left := by decide +kernel

private def box27477_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram2_run0 0 0 0 7 (56829338595475) true).map Grid.toRows)
private def box27477_14_gram2_right : Option (Grid 12) := box27477_14_gram2_rightRows.map Grid.ofRows
private theorem box27477_14_gram2_right_eq : splitChild? row27477Orientation.signs box27477_14_gram2_run0 0 0 0 7 (56829338595475) true = box27477_14_gram2_right := by decide +kernel

private def box27477_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram2_left.bind (run row27477Orientation.signs 32 0x3297739663959265976476936593957392735273956396537632632153219570735021303210639592659764957390739653765365216321532150219570735021309764957350735321967032707320))).map Grid.toRows)
private def box27477_14_gram3_run0 : Option (Grid 12) := box27477_14_gram3_run0Rows.map Grid.ofRows
private theorem box27477_14_gram3_run0_eq : (box27477_14_gram2_left.bind (run row27477Orientation.signs 32 0x3297739663959265976476936593957392735273956396537632632153219570735021303210639592659764957390739653765365216321532150219570735021309764957350735321967032707320)) = box27477_14_gram3_run0 := by decide +kernel

private def box27477_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram3_run0.bind (run row27477Orientation.signs 8 0x32977396639592659764769365939573))).map Grid.toRows)
private def box27477_14_gram3_run32 : Option (Grid 12) := box27477_14_gram3_run32Rows.map Grid.ofRows
private theorem box27477_14_gram3_run32_eq : (box27477_14_gram3_run0.bind (run row27477Orientation.signs 8 0x32977396639592659764769365939573)) = box27477_14_gram3_run32 := by decide +kernel

private theorem box27477_14_gram3_run : box27477_14_gram2_left.bind (run row27477Orientation.signs 40 0x3297739663959265976476936593957392735273956396537632632153219570735021303210639592659764957390739653765365216321532150219570735021309764957350735321967032707320) = box27477_14_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 8 0x3297739663959265976476936593957392735273956396537632632153219570735021303210639592659764957390739653765365216321532150219570735021309764957350735321967032707320 box27477_14_gram3_run0_eq (box27477_14_gram3_run32_eq)

def box27477_14_gram3 : Tree 12 := .close 40 0x3297739663959265976476936593957392735273956396537632632153219570735021303210639592659764957390739653765365216321532150219570735021309764957350735321967032707320
private theorem box27477_14_gram3_checked : box27477_14_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_14_gram3_run (by decide +kernel)

private def box27477_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram2_right.bind (run row27477Orientation.signs 8 0x60949764403143505471437196707130))).map Grid.toRows)
private def box27477_14_gram4_run0 : Option (Grid 12) := box27477_14_gram4_run0Rows.map Grid.ofRows
private theorem box27477_14_gram4_run0_eq : (box27477_14_gram2_right.bind (run row27477Orientation.signs 8 0x60949764403143505471437196707130)) = box27477_14_gram4_run0 := by decide +kernel

private theorem box27477_14_gram4_run : box27477_14_gram2_right.bind (run row27477Orientation.signs 8 0x60949764403143505471437196707130) = box27477_14_gram4_run0 :=
  box27477_14_gram4_run0_eq

private def box27477_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram4_run0 0 0 0 7 (70854826763857) false).map Grid.toRows)
private def box27477_14_gram4_left : Option (Grid 12) := box27477_14_gram4_leftRows.map Grid.ofRows
private theorem box27477_14_gram4_left_eq : splitChild? row27477Orientation.signs box27477_14_gram4_run0 0 0 0 7 (70854826763857) false = box27477_14_gram4_left := by decide +kernel

private def box27477_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram4_run0 0 0 0 7 (70854826763857) true).map Grid.toRows)
private def box27477_14_gram4_right : Option (Grid 12) := box27477_14_gram4_rightRows.map Grid.ofRows
private theorem box27477_14_gram4_right_eq : splitChild? row27477Orientation.signs box27477_14_gram4_run0 0 0 0 7 (70854826763857) true = box27477_14_gram4_right := by decide +kernel

private def box27477_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram4_left.bind (run row27477Orientation.signs 32 0x61749764765340317621632153214350213032106174765361525261506163215321502121303210609461742130321090737653403163215321435021309764547143719670327071307310))).map Grid.toRows)
private def box27477_14_gram5_run0 : Option (Grid 12) := box27477_14_gram5_run0Rows.map Grid.ofRows
private theorem box27477_14_gram5_run0_eq : (box27477_14_gram4_left.bind (run row27477Orientation.signs 32 0x61749764765340317621632153214350213032106174765361525261506163215321502121303210609461742130321090737653403163215321435021309764547143719670327071307310)) = box27477_14_gram5_run0 := by decide +kernel

private def box27477_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram5_run0.bind (run row27477Orientation.signs 6 0x617497647653403176216321))).map Grid.toRows)
private def box27477_14_gram5_run32 : Option (Grid 12) := box27477_14_gram5_run32Rows.map Grid.ofRows
private theorem box27477_14_gram5_run32_eq : (box27477_14_gram5_run0.bind (run row27477Orientation.signs 6 0x617497647653403176216321)) = box27477_14_gram5_run32 := by decide +kernel

private theorem box27477_14_gram5_run : box27477_14_gram4_left.bind (run row27477Orientation.signs 38 0x61749764765340317621632153214350213032106174765361525261506163215321502121303210609461742130321090737653403163215321435021309764547143719670327071307310) = box27477_14_gram5_run32 :=
  run_from_eq row27477Orientation.signs 32 6 0x61749764765340317621632153214350213032106174765361525261506163215321502121303210609461742130321090737653403163215321435021309764547143719670327071307310 box27477_14_gram5_run0_eq (box27477_14_gram5_run32_eq)

private def box27477_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram5_run32 0 0 1 7 (-125416611264561) false).map Grid.toRows)
private def box27477_14_gram5_left : Option (Grid 12) := box27477_14_gram5_leftRows.map Grid.ofRows
private theorem box27477_14_gram5_left_eq : splitChild? row27477Orientation.signs box27477_14_gram5_run32 0 0 1 7 (-125416611264561) false = box27477_14_gram5_left := by decide +kernel

private def box27477_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_14_gram5_run32 0 0 1 7 (-125416611264561) true).map Grid.toRows)
private def box27477_14_gram5_right : Option (Grid 12) := box27477_14_gram5_rightRows.map Grid.ofRows
private theorem box27477_14_gram5_right_eq : splitChild? row27477Orientation.signs box27477_14_gram5_run32 0 0 1 7 (-125416611264561) true = box27477_14_gram5_right := by decide +kernel

private def box27477_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram5_left.bind (run row27477Orientation.signs 9 0x976076206094907360724031762143707310))).map Grid.toRows)
private def box27477_14_gram6_run0 : Option (Grid 12) := box27477_14_gram6_run0Rows.map Grid.ofRows
private theorem box27477_14_gram6_run0_eq : (box27477_14_gram5_left.bind (run row27477Orientation.signs 9 0x976076206094907360724031762143707310)) = box27477_14_gram6_run0 := by decide +kernel

private theorem box27477_14_gram6_run : box27477_14_gram5_left.bind (run row27477Orientation.signs 9 0x976076206094907360724031762143707310) = box27477_14_gram6_run0 :=
  box27477_14_gram6_run0_eq

def box27477_14_gram6 : Tree 12 := .close 9 0x976076206094907360724031762143707310
private theorem box27477_14_gram6_checked : box27477_14_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27477_14_gram6_run (by decide +kernel)

private def box27477_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram5_right.bind (run row27477Orientation.signs 12 0x907373929072973292709764926442517621426561745471))).map Grid.toRows)
private def box27477_14_gram7_run0 : Option (Grid 12) := box27477_14_gram7_run0Rows.map Grid.ofRows
private theorem box27477_14_gram7_run0_eq : (box27477_14_gram5_right.bind (run row27477Orientation.signs 12 0x907373929072973292709764926442517621426561745471)) = box27477_14_gram7_run0 := by decide +kernel

private theorem box27477_14_gram7_run : box27477_14_gram5_right.bind (run row27477Orientation.signs 12 0x907373929072973292709764926442517621426561745471) = box27477_14_gram7_run0 :=
  box27477_14_gram7_run0_eq

def box27477_14_gram7 : Tree 12 := .close 12 0x907373929072973292709764926442517621426561745471
private theorem box27477_14_gram7_checked : box27477_14_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27477_14_gram7_run (by decide +kernel)

def box27477_14_gram5 : Tree 12 := .split 38 0x61749764765340317621632153214350213032106174765361525261506163215321502121303210609461742130321090737653403163215321435021309764547143719670327071307310 1 7 (-125416611264561) box27477_14_gram6 box27477_14_gram7
private theorem box27477_14_gram5_checked : box27477_14_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27477_14_gram5_run box27477_14_gram5_left_eq box27477_14_gram5_right_eq box27477_14_gram6_checked box27477_14_gram7_checked

private def box27477_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram4_right.bind (run row27477Orientation.signs 7 0x7096976490736072967076207310))).map Grid.toRows)
private def box27477_14_gram8_run0 : Option (Grid 12) := box27477_14_gram8_run0Rows.map Grid.ofRows
private theorem box27477_14_gram8_run0_eq : (box27477_14_gram4_right.bind (run row27477Orientation.signs 7 0x7096976490736072967076207310)) = box27477_14_gram8_run0 := by decide +kernel

private theorem box27477_14_gram8_run : box27477_14_gram4_right.bind (run row27477Orientation.signs 7 0x7096976490736072967076207310) = box27477_14_gram8_run0 :=
  box27477_14_gram8_run0_eq

def box27477_14_gram8 : Tree 12 := .close 7 0x7096976490736072967076207310
private theorem box27477_14_gram8_checked : box27477_14_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27477_14_gram8_run (by decide +kernel)

def box27477_14_gram4 : Tree 12 := .split 8 0x60949764403143505471437196707130 0 7 (70854826763857) box27477_14_gram5 box27477_14_gram8
private theorem box27477_14_gram4_checked : box27477_14_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_14_gram4_run box27477_14_gram4_left_eq box27477_14_gram4_right_eq box27477_14_gram5_checked box27477_14_gram8_checked

def box27477_14_gram2 : Tree 12 := .split 7 0x7653954153219173327176217321 0 7 (56829338595475) box27477_14_gram3 box27477_14_gram4
private theorem box27477_14_gram2_checked : box27477_14_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_14_gram2_run box27477_14_gram2_left_eq box27477_14_gram2_right_eq box27477_14_gram3_checked box27477_14_gram4_checked

private def box27477_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram1_right.bind (run row27477Orientation.signs 32 0x659395325261954192316521632153219540321091762165639461749264615254714371526176514251764196316521632191764265716521656174547176517641))).map Grid.toRows)
private def box27477_14_gram9_run0 : Option (Grid 12) := box27477_14_gram9_run0Rows.map Grid.ofRows
private theorem box27477_14_gram9_run0_eq : (box27477_14_gram1_right.bind (run row27477Orientation.signs 32 0x659395325261954192316521632153219540321091762165639461749264615254714371526176514251764196316521632191764265716521656174547176517641)) = box27477_14_gram9_run0 := by decide +kernel

private def box27477_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram9_run0.bind (run row27477Orientation.signs 1 0x6593))).map Grid.toRows)
private def box27477_14_gram9_run32 : Option (Grid 12) := box27477_14_gram9_run32Rows.map Grid.ofRows
private theorem box27477_14_gram9_run32_eq : (box27477_14_gram9_run0.bind (run row27477Orientation.signs 1 0x6593)) = box27477_14_gram9_run32 := by decide +kernel

private theorem box27477_14_gram9_run : box27477_14_gram1_right.bind (run row27477Orientation.signs 33 0x659395325261954192316521632153219540321091762165639461749264615254714371526176514251764196316521632191764265716521656174547176517641) = box27477_14_gram9_run32 :=
  run_from_eq row27477Orientation.signs 32 1 0x659395325261954192316521632153219540321091762165639461749264615254714371526176514251764196316521632191764265716521656174547176517641 box27477_14_gram9_run0_eq (box27477_14_gram9_run32_eq)

def box27477_14_gram9 : Tree 12 := .close 33 0x659395325261954192316521632153219540321091762165639461749264615254714371526176514251764196316521632191764265716521656174547176517641
private theorem box27477_14_gram9_checked : box27477_14_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_14_gram9_run (by decide +kernel)

def box27477_14_gram1 : Tree 12 := .split 0 0x0 1 7 (-114514541966749) box27477_14_gram2 box27477_14_gram9
private theorem box27477_14_gram1_checked : box27477_14_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_14_gram1_run box27477_14_gram1_left_eq box27477_14_gram1_right_eq box27477_14_gram2_checked box27477_14_gram9_checked

private def box27477_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_14_gram0_right.bind (run row27477Orientation.signs 7 0x9460964060949064607296507640))).map Grid.toRows)
private def box27477_14_gram10_run0 : Option (Grid 12) := box27477_14_gram10_run0Rows.map Grid.ofRows
private theorem box27477_14_gram10_run0_eq : (box27477_14_gram0_right.bind (run row27477Orientation.signs 7 0x9460964060949064607296507640)) = box27477_14_gram10_run0 := by decide +kernel

private theorem box27477_14_gram10_run : box27477_14_gram0_right.bind (run row27477Orientation.signs 7 0x9460964060949064607296507640) = box27477_14_gram10_run0 :=
  box27477_14_gram10_run0_eq

def box27477_14_gram10 : Tree 12 := .close 7 0x9460964060949064607296507640
private theorem box27477_14_gram10_checked : box27477_14_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box27477_14_gram10_run (by decide +kernel)

def box27477_14_gram0 : Tree 12 := .split 46 0x5061609496506094506195419650609454734361954165216321602150219650321021659573547354614361506195416321602173526352615260525461526150616521502163203210216554736152605252616521439021509140 0 7 (84880314932240) box27477_14_gram1 box27477_14_gram10
private theorem box27477_14_gram0_checked : box27477_14_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_14_start = true :=
  Tree.checkToFrom_split_eq box27477_14_gram0_run box27477_14_gram0_left_eq box27477_14_gram0_right_eq box27477_14_gram1_checked box27477_14_gram10_checked

def box27477_14 : CoherenceTree 12 := .box box27477_14_gram0

theorem box27477_14_checked : box27477_14.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27477_14_gram0)
    box27477_14_start_eq box27477_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
