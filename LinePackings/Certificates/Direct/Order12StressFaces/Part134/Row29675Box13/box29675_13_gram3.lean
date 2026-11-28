module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box13.Bounds

/-! # Gram checks for row 29675 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_13_gram3_run0 : Option (Grid 12) := box29675_13_gram3_run0Rows.map Grid.ofRows
private theorem box29675_13_gram3_run0_eq : (box29675_13_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_13_gram3_run0 := by decide +kernel

private theorem box29675_13_gram3_run : box29675_13_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_13_gram3_run0 :=
  box29675_13_gram3_run0_eq

private def box29675_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram3_run0 0 0 1 8 (-70646293411742) false).map Grid.toRows)
private def box29675_13_gram3_left : Option (Grid 12) := box29675_13_gram3_leftRows.map Grid.ofRows
private theorem box29675_13_gram3_left_eq : splitChild? row29675Orientation.signs box29675_13_gram3_run0 0 0 1 8 (-70646293411742) false = box29675_13_gram3_left := by decide +kernel

private def box29675_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram3_run0 0 0 1 8 (-70646293411742) true).map Grid.toRows)
private def box29675_13_gram3_right : Option (Grid 12) := box29675_13_gram3_rightRows.map Grid.ofRows
private theorem box29675_13_gram3_right_eq : splitChild? row29675Orientation.signs box29675_13_gram3_run0 0 0 1 8 (-70646293411742) true = box29675_13_gram3_right := by decide +kernel

private def box29675_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram3_left.bind (run row29675Orientation.signs 3 0x6182b8919281))).map Grid.toRows)
private def box29675_13_gram4_run0 : Option (Grid 12) := box29675_13_gram4_run0Rows.map Grid.ofRows
private theorem box29675_13_gram4_run0_eq : (box29675_13_gram3_left.bind (run row29675Orientation.signs 3 0x6182b8919281)) = box29675_13_gram4_run0 := by decide +kernel

private theorem box29675_13_gram4_run : box29675_13_gram3_left.bind (run row29675Orientation.signs 3 0x6182b8919281) = box29675_13_gram4_run0 :=
  box29675_13_gram4_run0_eq

private def box29675_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram4_run0 0 0 0 8 (73746222335493) false).map Grid.toRows)
private def box29675_13_gram4_left : Option (Grid 12) := box29675_13_gram4_leftRows.map Grid.ofRows
private theorem box29675_13_gram4_left_eq : splitChild? row29675Orientation.signs box29675_13_gram4_run0 0 0 0 8 (73746222335493) false = box29675_13_gram4_left := by decide +kernel

private def box29675_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram4_run0 0 0 0 8 (73746222335493) true).map Grid.toRows)
private def box29675_13_gram4_right : Option (Grid 12) := box29675_13_gram4_rightRows.map Grid.ofRows
private theorem box29675_13_gram4_right_eq : splitChild? row29675Orientation.signs box29675_13_gram4_run0 0 0 0 8 (73746222335493) true = box29675_13_gram4_right := by decide +kernel

private def box29675_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740))).map Grid.toRows)
private def box29675_13_gram5_run0 : Option (Grid 12) := box29675_13_gram5_run0Rows.map Grid.ofRows
private theorem box29675_13_gram5_run0_eq : (box29675_13_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740)) = box29675_13_gram5_run0 := by decide +kernel

private theorem box29675_13_gram5_run : box29675_13_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740) = box29675_13_gram5_run0 :=
  box29675_13_gram5_run0_eq

def box29675_13_gram5 : Tree 12 := .close 6 0x106360727082608276808740
private theorem box29675_13_gram5_checked : box29675_13_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram5_run (by decide +kernel)

private theorem box29675_13_gram6_run : box29675_13_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_13_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_13_gram4_right

private def box29675_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram4_right 0 0 1 8 (-92128294066449) false).map Grid.toRows)
private def box29675_13_gram6_left : Option (Grid 12) := box29675_13_gram6_leftRows.map Grid.ofRows
private theorem box29675_13_gram6_left_eq : splitChild? row29675Orientation.signs box29675_13_gram4_right 0 0 1 8 (-92128294066449) false = box29675_13_gram6_left := by decide +kernel

private def box29675_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram4_right 0 0 1 8 (-92128294066449) true).map Grid.toRows)
private def box29675_13_gram6_right : Option (Grid 12) := box29675_13_gram6_rightRows.map Grid.ofRows
private theorem box29675_13_gram6_right_eq : splitChild? row29675Orientation.signs box29675_13_gram4_right 0 0 1 8 (-92128294066449) true = box29675_13_gram6_right := by decide +kernel

private def box29675_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram6_left.bind (run row29675Orientation.signs 9 0xb081b451b298b1856182b891548192819081))).map Grid.toRows)
private def box29675_13_gram7_run0 : Option (Grid 12) := box29675_13_gram7_run0Rows.map Grid.ofRows
private theorem box29675_13_gram7_run0_eq : (box29675_13_gram6_left.bind (run row29675Orientation.signs 9 0xb081b451b298b1856182b891548192819081)) = box29675_13_gram7_run0 := by decide +kernel

private theorem box29675_13_gram7_run : box29675_13_gram6_left.bind (run row29675Orientation.signs 9 0xb081b451b298b1856182b891548192819081) = box29675_13_gram7_run0 :=
  box29675_13_gram7_run0_eq

private def box29675_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram7_run0 0 0 0 8 (94777452432205) false).map Grid.toRows)
private def box29675_13_gram7_left : Option (Grid 12) := box29675_13_gram7_leftRows.map Grid.ofRows
private theorem box29675_13_gram7_left_eq : splitChild? row29675Orientation.signs box29675_13_gram7_run0 0 0 0 8 (94777452432205) false = box29675_13_gram7_left := by decide +kernel

private def box29675_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram7_run0 0 0 0 8 (94777452432205) true).map Grid.toRows)
private def box29675_13_gram7_right : Option (Grid 12) := box29675_13_gram7_rightRows.map Grid.ofRows
private theorem box29675_13_gram7_right_eq : splitChild? row29675Orientation.signs box29675_13_gram7_run0 0 0 0 8 (94777452432205) true = box29675_13_gram7_right := by decide +kernel

private def box29675_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06271846082768087408720))).map Grid.toRows)
private def box29675_13_gram8_run0 : Option (Grid 12) := box29675_13_gram8_run0Rows.map Grid.ofRows
private theorem box29675_13_gram8_run0_eq : (box29675_13_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06271846082768087408720)) = box29675_13_gram8_run0 := by decide +kernel

private theorem box29675_13_gram8_run : box29675_13_gram7_left.bind (run row29675Orientation.signs 8 0xb7a6ba40b06271846082768087408720) = box29675_13_gram8_run0 :=
  box29675_13_gram8_run0_eq

private def box29675_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram8_run0 0 0 1 8 (-102869294393802) false).map Grid.toRows)
private def box29675_13_gram8_left : Option (Grid 12) := box29675_13_gram8_leftRows.map Grid.ofRows
private theorem box29675_13_gram8_left_eq : splitChild? row29675Orientation.signs box29675_13_gram8_run0 0 0 1 8 (-102869294393802) false = box29675_13_gram8_left := by decide +kernel

private def box29675_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram8_run0 0 0 1 8 (-102869294393802) true).map Grid.toRows)
private def box29675_13_gram8_right : Option (Grid 12) := box29675_13_gram8_rightRows.map Grid.ofRows
private theorem box29675_13_gram8_right_eq : splitChild? row29675Orientation.signs box29675_13_gram8_run0 0 0 1 8 (-102869294393802) true = box29675_13_gram8_right := by decide +kernel

private def box29675_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram8_left.bind (run row29675Orientation.signs 26 0x4321438021308320321042b721b7b7a67681b721ba402130b2986187b485b18571846183b891b78154819281b081b85132808310))).map Grid.toRows)
private def box29675_13_gram9_run0 : Option (Grid 12) := box29675_13_gram9_run0Rows.map Grid.ofRows
private theorem box29675_13_gram9_run0_eq : (box29675_13_gram8_left.bind (run row29675Orientation.signs 26 0x4321438021308320321042b721b7b7a67681b721ba402130b2986187b485b18571846183b891b78154819281b081b85132808310)) = box29675_13_gram9_run0 := by decide +kernel

private theorem box29675_13_gram9_run : box29675_13_gram8_left.bind (run row29675Orientation.signs 26 0x4321438021308320321042b721b7b7a67681b721ba402130b2986187b485b18571846183b891b78154819281b081b85132808310) = box29675_13_gram9_run0 :=
  box29675_13_gram9_run0_eq

def box29675_13_gram9 : Tree 12 := .close 26 0x4321438021308320321042b721b7b7a67681b721ba402130b2986187b485b18571846183b891b78154819281b081b85132808310
private theorem box29675_13_gram9_checked : box29675_13_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram9_run (by decide +kernel)

private def box29675_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851))).map Grid.toRows)
private def box29675_13_gram10_run0 : Option (Grid 12) := box29675_13_gram10_run0Rows.map Grid.ofRows
private theorem box29675_13_gram10_run0_eq : (box29675_13_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851)) = box29675_13_gram10_run0 := by decide +kernel

private theorem box29675_13_gram10_run : box29675_13_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851) = box29675_13_gram10_run0 :=
  box29675_13_gram10_run0_eq

private def box29675_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram10_run0 0 0 0 8 (84261837383849) false).map Grid.toRows)
private def box29675_13_gram10_left : Option (Grid 12) := box29675_13_gram10_leftRows.map Grid.ofRows
private theorem box29675_13_gram10_left_eq : splitChild? row29675Orientation.signs box29675_13_gram10_run0 0 0 0 8 (84261837383849) false = box29675_13_gram10_left := by decide +kernel

private def box29675_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram10_run0 0 0 0 8 (84261837383849) true).map Grid.toRows)
private def box29675_13_gram10_right : Option (Grid 12) := box29675_13_gram10_rightRows.map Grid.ofRows
private theorem box29675_13_gram10_right_eq : splitChild? row29675Orientation.signs box29675_13_gram10_run0 0 0 0 8 (84261837383849) true = box29675_13_gram10_right := by decide +kernel

private def box29675_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram10_left.bind (run row29675Orientation.signs 13 0xb2712180b7402130b7a67184b781408176803280874087208310))).map Grid.toRows)
private def box29675_13_gram11_run0 : Option (Grid 12) := box29675_13_gram11_run0Rows.map Grid.ofRows
private theorem box29675_13_gram11_run0_eq : (box29675_13_gram10_left.bind (run row29675Orientation.signs 13 0xb2712180b7402130b7a67184b781408176803280874087208310)) = box29675_13_gram11_run0 := by decide +kernel

private theorem box29675_13_gram11_run : box29675_13_gram10_left.bind (run row29675Orientation.signs 13 0xb2712180b7402130b7a67184b781408176803280874087208310) = box29675_13_gram11_run0 :=
  box29675_13_gram11_run0_eq

def box29675_13_gram11 : Tree 12 := .close 13 0xb2712180b7402130b7a67184b781408176803280874087208310
private theorem box29675_13_gram11_checked : box29675_13_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram11_run (by decide +kernel)

private def box29675_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram10_right.bind (run row29675Orientation.signs 18 0x412042b7b7a676804280ba40b7408740b78140814251403143502130b7a6508132808310))).map Grid.toRows)
private def box29675_13_gram12_run0 : Option (Grid 12) := box29675_13_gram12_run0Rows.map Grid.ofRows
private theorem box29675_13_gram12_run0_eq : (box29675_13_gram10_right.bind (run row29675Orientation.signs 18 0x412042b7b7a676804280ba40b7408740b78140814251403143502130b7a6508132808310)) = box29675_13_gram12_run0 := by decide +kernel

private theorem box29675_13_gram12_run : box29675_13_gram10_right.bind (run row29675Orientation.signs 18 0x412042b7b7a676804280ba40b7408740b78140814251403143502130b7a6508132808310) = box29675_13_gram12_run0 :=
  box29675_13_gram12_run0_eq

def box29675_13_gram12 : Tree 12 := .close 18 0x412042b7b7a676804280ba40b7408740b78140814251403143502130b7a6508132808310
private theorem box29675_13_gram12_checked : box29675_13_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram12_run (by decide +kernel)

def box29675_13_gram10 : Tree 12 := .split 6 0xba40b094b48554814381b851 0 8 (84261837383849) box29675_13_gram11 box29675_13_gram12
private theorem box29675_13_gram10_checked : box29675_13_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram10_run box29675_13_gram10_left_eq box29675_13_gram10_right_eq box29675_13_gram11_checked box29675_13_gram12_checked

def box29675_13_gram8 : Tree 12 := .split 8 0xb7a6ba40b06271846082768087408720 1 8 (-102869294393802) box29675_13_gram9 box29675_13_gram10
private theorem box29675_13_gram8_checked : box29675_13_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram8_run box29675_13_gram8_left_eq box29675_13_gram8_right_eq box29675_13_gram9_checked box29675_13_gram10_checked

private def box29675_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram7_right.bind (run row29675Orientation.signs 12 0xb7a04350ba40b09471846583618390815081218087408310))).map Grid.toRows)
private def box29675_13_gram13_run0 : Option (Grid 12) := box29675_13_gram13_run0Rows.map Grid.ofRows
private theorem box29675_13_gram13_run0_eq : (box29675_13_gram7_right.bind (run row29675Orientation.signs 12 0xb7a04350ba40b09471846583618390815081218087408310)) = box29675_13_gram13_run0 := by decide +kernel

private theorem box29675_13_gram13_run : box29675_13_gram7_right.bind (run row29675Orientation.signs 12 0xb7a04350ba40b09471846583618390815081218087408310) = box29675_13_gram13_run0 :=
  box29675_13_gram13_run0_eq

private def box29675_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram13_run0 0 0 1 8 (-102869294393802) false).map Grid.toRows)
private def box29675_13_gram13_left : Option (Grid 12) := box29675_13_gram13_leftRows.map Grid.ofRows
private theorem box29675_13_gram13_left_eq : splitChild? row29675Orientation.signs box29675_13_gram13_run0 0 0 1 8 (-102869294393802) false = box29675_13_gram13_left := by decide +kernel

private def box29675_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram13_run0 0 0 1 8 (-102869294393802) true).map Grid.toRows)
private def box29675_13_gram13_right : Option (Grid 12) := box29675_13_gram13_rightRows.map Grid.ofRows
private theorem box29675_13_gram13_right_eq : splitChild? row29675Orientation.signs box29675_13_gram13_run0 0 0 1 8 (-102869294393802) true = box29675_13_gram13_right := by decide +kernel

private def box29675_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram13_left.bind (run row29675Orientation.signs 32 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b851645153414231638032807350ba4075408310b298b485b185758471846583528361832183508361826082b89154815381438192813281b0815081b8518031872132808310))).map Grid.toRows)
private def box29675_13_gram14_run0 : Option (Grid 12) := box29675_13_gram14_run0Rows.map Grid.ofRows
private theorem box29675_13_gram14_run0_eq : (box29675_13_gram13_left.bind (run row29675Orientation.signs 32 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b851645153414231638032807350ba4075408310b298b485b185758471846583528361832183508361826082b89154815381438192813281b0815081b8518031872132808310)) = box29675_13_gram14_run0 := by decide +kernel

private def box29675_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram14_run0.bind (run row29675Orientation.signs 16 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b85164515341))).map Grid.toRows)
private def box29675_13_gram14_run32 : Option (Grid 12) := box29675_13_gram14_run32Rows.map Grid.ofRows
private theorem box29675_13_gram14_run32_eq : (box29675_13_gram14_run0.bind (run row29675Orientation.signs 16 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b85164515341)) = box29675_13_gram14_run32 := by decide +kernel

private theorem box29675_13_gram14_run : box29675_13_gram13_left.bind (run row29675Orientation.signs 48 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b851645153414231638032807350ba4075408310b298b485b185758471846583528361832183508361826082b89154815381438192813281b0815081b8518031872132808310) = box29675_13_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 16 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b851645153414231638032807350ba4075408310b298b485b185758471846583528361832183508361826082b89154815381438192813281b0815081b8518031872132808310 box29675_13_gram14_run0_eq (box29675_13_gram14_run32_eq)

def box29675_13_gram14 : Tree 12 := .close 48 0x412042b7b7a6b4a6b4857653645365b2657264727352b7817681b851645153414231638032807350ba4075408310b298b485b185758471846583528361832183508361826082b89154815381438192813281b0815081b8518031872132808310
private theorem box29675_13_gram14_checked : box29675_13_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram14_run (by decide +kernel)

private def box29675_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram13_right.bind (run row29675Orientation.signs 32 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7b7a660b27681a4b0b07571b4b0744031b470a4704350b74087407540b7a6b094b7817681534140314350ba40874040314350b48575849681548143815081b851))).map Grid.toRows)
private def box29675_13_gram15_run0 : Option (Grid 12) := box29675_13_gram15_run0Rows.map Grid.ofRows
private theorem box29675_13_gram15_run0_eq : (box29675_13_gram13_right.bind (run row29675Orientation.signs 32 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7b7a660b27681a4b0b07571b4b0744031b470a4704350b74087407540b7a6b094b7817681534140314350ba40874040314350b48575849681548143815081b851)) = box29675_13_gram15_run0 := by decide +kernel

private def box29675_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram15_run0.bind (run row29675Orientation.signs 32 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7))).map Grid.toRows)
private def box29675_13_gram15_run32 : Option (Grid 12) := box29675_13_gram15_run32Rows.map Grid.ofRows
private theorem box29675_13_gram15_run32_eq : (box29675_13_gram15_run0.bind (run row29675Orientation.signs 32 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7)) = box29675_13_gram15_run32 := by decide +kernel

private def box29675_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram15_run32.bind (run row29675Orientation.signs 5 0x60426032648163813281))).map Grid.toRows)
private def box29675_13_gram15_run64 : Option (Grid 12) := box29675_13_gram15_run64Rows.map Grid.ofRows
private theorem box29675_13_gram15_run64_eq : (box29675_13_gram15_run32.bind (run row29675Orientation.signs 5 0x60426032648163813281)) = box29675_13_gram15_run64 := by decide +kernel

private theorem box29675_13_gram15_run : box29675_13_gram13_right.bind (run row29675Orientation.signs 69 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7b7a660b27681a4b0b07571b4b0744031b470a4704350b74087407540b7a6b094b7817681534140314350ba40874040314350b48575849681548143815081b851) = box29675_13_gram15_run64 :=
  run_from_eq row29675Orientation.signs 32 37 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7b7a660b27681a4b0b07571b4b0744031b470a4704350b74087407540b7a6b094b7817681534140314350ba40874040314350b48575849681548143815081b851 box29675_13_gram15_run0_eq (run_from_eq row29675Orientation.signs 32 5 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7 box29675_13_gram15_run32_eq (box29675_13_gram15_run64_eq))

def box29675_13_gram15 : Tree 12 := .close 69 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26176ba64a761846451a4b042b07680a470ba40b74064a76194b07460b2a4b064a7b7a696b4b0747680b47064a7b7a660b27681a4b0b07571b4b0744031b470a4704350b74087407540b7a6b094b7817681534140314350ba40874040314350b48575849681548143815081b851
private theorem box29675_13_gram15_checked : box29675_13_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram15_run (by decide +kernel)

def box29675_13_gram13 : Tree 12 := .split 12 0xb7a04350ba40b09471846583618390815081218087408310 1 8 (-102869294393802) box29675_13_gram14 box29675_13_gram15
private theorem box29675_13_gram13_checked : box29675_13_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram13_run box29675_13_gram13_left_eq box29675_13_gram13_right_eq box29675_13_gram14_checked box29675_13_gram15_checked

def box29675_13_gram7 : Tree 12 := .split 9 0xb081b451b298b1856182b891548192819081 0 8 (94777452432205) box29675_13_gram8 box29675_13_gram13
private theorem box29675_13_gram7_checked : box29675_13_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram7_run box29675_13_gram7_left_eq box29675_13_gram7_right_eq box29675_13_gram8_checked box29675_13_gram13_checked

private theorem box29675_13_gram16_run : box29675_13_gram6_right.bind (run row29675Orientation.signs 0 0x0) = box29675_13_gram6_right :=
  run_from_zero row29675Orientation.signs 0 box29675_13_gram6_right

private def box29675_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram6_right 0 0 0 8 (94777452432205) false).map Grid.toRows)
private def box29675_13_gram16_left : Option (Grid 12) := box29675_13_gram16_leftRows.map Grid.ofRows
private theorem box29675_13_gram16_left_eq : splitChild? row29675Orientation.signs box29675_13_gram6_right 0 0 0 8 (94777452432205) false = box29675_13_gram16_left := by decide +kernel

private def box29675_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram6_right 0 0 0 8 (94777452432205) true).map Grid.toRows)
private def box29675_13_gram16_right : Option (Grid 12) := box29675_13_gram16_rightRows.map Grid.ofRows
private theorem box29675_13_gram16_right_eq : splitChild? row29675Orientation.signs box29675_13_gram6_right 0 0 0 8 (94777452432205) true = box29675_13_gram16_right := by decide +kernel

private def box29675_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram16_left.bind (run row29675Orientation.signs 13 0x7680213087203210708287402130a87460824081328087408310))).map Grid.toRows)
private def box29675_13_gram17_run0 : Option (Grid 12) := box29675_13_gram17_run0Rows.map Grid.ofRows
private theorem box29675_13_gram17_run0_eq : (box29675_13_gram16_left.bind (run row29675Orientation.signs 13 0x7680213087203210708287402130a87460824081328087408310)) = box29675_13_gram17_run0 := by decide +kernel

private theorem box29675_13_gram17_run : box29675_13_gram16_left.bind (run row29675Orientation.signs 13 0x7680213087203210708287402130a87460824081328087408310) = box29675_13_gram17_run0 :=
  box29675_13_gram17_run0_eq

private def box29675_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram17_run0 0 0 1 8 (-81387293739096) false).map Grid.toRows)
private def box29675_13_gram17_left : Option (Grid 12) := box29675_13_gram17_leftRows.map Grid.ofRows
private theorem box29675_13_gram17_left_eq : splitChild? row29675Orientation.signs box29675_13_gram17_run0 0 0 1 8 (-81387293739096) false = box29675_13_gram17_left := by decide +kernel

private def box29675_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram17_run0 0 0 1 8 (-81387293739096) true).map Grid.toRows)
private def box29675_13_gram17_right : Option (Grid 12) := box29675_13_gram17_rightRows.map Grid.ofRows
private theorem box29675_13_gram17_right_eq : splitChild? row29675Orientation.signs box29675_13_gram17_run0 0 0 1 8 (-81387293739096) true = box29675_13_gram17_right := by decide +kernel

private def box29675_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram17_left.bind (run row29675Orientation.signs 32 0xb27575b2b752b271b721b7a675847184b261ba217621a280a8408720a18670828672617271626132b781b261b8517621a870a470874032106187b7a6b18571846132b8915481528140812180))).map Grid.toRows)
private def box29675_13_gram18_run0 : Option (Grid 12) := box29675_13_gram18_run0Rows.map Grid.ofRows
private theorem box29675_13_gram18_run0_eq : (box29675_13_gram17_left.bind (run row29675Orientation.signs 32 0xb27575b2b752b271b721b7a675847184b261ba217621a280a8408720a18670828672617271626132b781b261b8517621a870a470874032106187b7a6b18571846132b8915481528140812180)) = box29675_13_gram18_run0 := by decide +kernel

private def box29675_13_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram18_run0.bind (run row29675Orientation.signs 6 0xb27575b2b752b271b721b7a6))).map Grid.toRows)
private def box29675_13_gram18_run32 : Option (Grid 12) := box29675_13_gram18_run32Rows.map Grid.ofRows
private theorem box29675_13_gram18_run32_eq : (box29675_13_gram18_run0.bind (run row29675Orientation.signs 6 0xb27575b2b752b271b721b7a6)) = box29675_13_gram18_run32 := by decide +kernel

private theorem box29675_13_gram18_run : box29675_13_gram17_left.bind (run row29675Orientation.signs 38 0xb27575b2b752b271b721b7a675847184b261ba217621a280a8408720a18670828672617271626132b781b261b8517621a870a470874032106187b7a6b18571846132b8915481528140812180) = box29675_13_gram18_run32 :=
  run_from_eq row29675Orientation.signs 32 6 0xb27575b2b752b271b721b7a675847184b261ba217621a280a8408720a18670828672617271626132b781b261b8517621a870a470874032106187b7a6b18571846132b8915481528140812180 box29675_13_gram18_run0_eq (box29675_13_gram18_run32_eq)

def box29675_13_gram18 : Tree 12 := .close 38 0xb27575b2b752b271b721b7a675847184b261ba217621a280a8408720a18670828672617271626132b781b261b8517621a870a470874032106187b7a6b18571846132b8915481528140812180
private theorem box29675_13_gram18_checked : box29675_13_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram18_run (by decide +kernel)

private def box29675_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram17_right.bind (run row29675Orientation.signs 7 0x1063607276807082867287404081))).map Grid.toRows)
private def box29675_13_gram19_run0 : Option (Grid 12) := box29675_13_gram19_run0Rows.map Grid.ofRows
private theorem box29675_13_gram19_run0_eq : (box29675_13_gram17_right.bind (run row29675Orientation.signs 7 0x1063607276807082867287404081)) = box29675_13_gram19_run0 := by decide +kernel

private theorem box29675_13_gram19_run : box29675_13_gram17_right.bind (run row29675Orientation.signs 7 0x1063607276807082867287404081) = box29675_13_gram19_run0 :=
  box29675_13_gram19_run0_eq

def box29675_13_gram19 : Tree 12 := .close 7 0x1063607276807082867287404081
private theorem box29675_13_gram19_checked : box29675_13_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram19_run (by decide +kernel)

def box29675_13_gram17 : Tree 12 := .split 13 0x7680213087203210708287402130a87460824081328087408310 1 8 (-81387293739096) box29675_13_gram18 box29675_13_gram19
private theorem box29675_13_gram17_checked : box29675_13_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram17_run box29675_13_gram17_left_eq box29675_13_gram17_right_eq box29675_13_gram18_checked box29675_13_gram19_checked

private def box29675_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram16_right.bind (run row29675Orientation.signs 2 0x90818740))).map Grid.toRows)
private def box29675_13_gram20_run0 : Option (Grid 12) := box29675_13_gram20_run0Rows.map Grid.ofRows
private theorem box29675_13_gram20_run0_eq : (box29675_13_gram16_right.bind (run row29675Orientation.signs 2 0x90818740)) = box29675_13_gram20_run0 := by decide +kernel

private theorem box29675_13_gram20_run : box29675_13_gram16_right.bind (run row29675Orientation.signs 2 0x90818740) = box29675_13_gram20_run0 :=
  box29675_13_gram20_run0_eq

private def box29675_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram20_run0 0 0 1 8 (-81387293739096) false).map Grid.toRows)
private def box29675_13_gram20_left : Option (Grid 12) := box29675_13_gram20_leftRows.map Grid.ofRows
private theorem box29675_13_gram20_left_eq : splitChild? row29675Orientation.signs box29675_13_gram20_run0 0 0 1 8 (-81387293739096) false = box29675_13_gram20_left := by decide +kernel

private def box29675_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram20_run0 0 0 1 8 (-81387293739096) true).map Grid.toRows)
private def box29675_13_gram20_right : Option (Grid 12) := box29675_13_gram20_rightRows.map Grid.ofRows
private theorem box29675_13_gram20_right_eq : splitChild? row29675Orientation.signs box29675_13_gram20_run0 0 0 1 8 (-81387293739096) true = box29675_13_gram20_right := by decide +kernel

private def box29675_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram20_left.bind (run row29675Orientation.signs 8 0x4350b485b851b1857184b89154815081))).map Grid.toRows)
private def box29675_13_gram21_run0 : Option (Grid 12) := box29675_13_gram21_run0Rows.map Grid.ofRows
private theorem box29675_13_gram21_run0_eq : (box29675_13_gram20_left.bind (run row29675Orientation.signs 8 0x4350b485b851b1857184b89154815081)) = box29675_13_gram21_run0 := by decide +kernel

private theorem box29675_13_gram21_run : box29675_13_gram20_left.bind (run row29675Orientation.signs 8 0x4350b485b851b1857184b89154815081) = box29675_13_gram21_run0 :=
  box29675_13_gram21_run0_eq

private def box29675_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram21_run0 0 0 0 8 (105293067480561) false).map Grid.toRows)
private def box29675_13_gram21_left : Option (Grid 12) := box29675_13_gram21_leftRows.map Grid.ofRows
private theorem box29675_13_gram21_left_eq : splitChild? row29675Orientation.signs box29675_13_gram21_run0 0 0 0 8 (105293067480561) false = box29675_13_gram21_left := by decide +kernel

private def box29675_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram21_run0 0 0 0 8 (105293067480561) true).map Grid.toRows)
private def box29675_13_gram21_right : Option (Grid 12) := box29675_13_gram21_rightRows.map Grid.ofRows
private theorem box29675_13_gram21_right_eq : splitChild? row29675Orientation.signs box29675_13_gram21_run0 0 0 0 8 (105293067480561) true = box29675_13_gram21_right := by decide +kernel

private def box29675_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram21_left.bind (run row29675Orientation.signs 10 0x8740403176802130758460824381328087408310))).map Grid.toRows)
private def box29675_13_gram22_run0 : Option (Grid 12) := box29675_13_gram22_run0Rows.map Grid.ofRows
private theorem box29675_13_gram22_run0_eq : (box29675_13_gram21_left.bind (run row29675Orientation.signs 10 0x8740403176802130758460824381328087408310)) = box29675_13_gram22_run0 := by decide +kernel

private theorem box29675_13_gram22_run : box29675_13_gram21_left.bind (run row29675Orientation.signs 10 0x8740403176802130758460824381328087408310) = box29675_13_gram22_run0 :=
  box29675_13_gram22_run0_eq

private def box29675_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram22_run0 0 0 1 8 (-86757793902773) false).map Grid.toRows)
private def box29675_13_gram22_left : Option (Grid 12) := box29675_13_gram22_leftRows.map Grid.ofRows
private theorem box29675_13_gram22_left_eq : splitChild? row29675Orientation.signs box29675_13_gram22_run0 0 0 1 8 (-86757793902773) false = box29675_13_gram22_left := by decide +kernel

private def box29675_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram22_run0 0 0 1 8 (-86757793902773) true).map Grid.toRows)
private def box29675_13_gram22_right : Option (Grid 12) := box29675_13_gram22_rightRows.map Grid.ofRows
private theorem box29675_13_gram22_right_eq : splitChild? row29675Orientation.signs box29675_13_gram22_run0 0 0 1 8 (-86757793902773) true = box29675_13_gram22_right := by decide +kernel

private def box29675_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram22_left.bind (run row29675Orientation.signs 32 0xb27442b0b280b870b470b740b7a6b0757584b05276804280ba40b7408740b7a6b485b0945084b7814081b85142314031ba40b485b185b0947184b754b89194815481438190815081))).map Grid.toRows)
private def box29675_13_gram23_run0 : Option (Grid 12) := box29675_13_gram23_run0Rows.map Grid.ofRows
private theorem box29675_13_gram23_run0_eq : (box29675_13_gram22_left.bind (run row29675Orientation.signs 32 0xb27442b0b280b870b470b740b7a6b0757584b05276804280ba40b7408740b7a6b485b0945084b7814081b85142314031ba40b485b185b0947184b754b89194815481438190815081)) = box29675_13_gram23_run0 := by decide +kernel

private def box29675_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram23_run0.bind (run row29675Orientation.signs 4 0xb27442b0b280b870))).map Grid.toRows)
private def box29675_13_gram23_run32 : Option (Grid 12) := box29675_13_gram23_run32Rows.map Grid.ofRows
private theorem box29675_13_gram23_run32_eq : (box29675_13_gram23_run0.bind (run row29675Orientation.signs 4 0xb27442b0b280b870)) = box29675_13_gram23_run32 := by decide +kernel

private theorem box29675_13_gram23_run : box29675_13_gram22_left.bind (run row29675Orientation.signs 36 0xb27442b0b280b870b470b740b7a6b0757584b05276804280ba40b7408740b7a6b485b0945084b7814081b85142314031ba40b485b185b0947184b754b89194815481438190815081) = box29675_13_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0xb27442b0b280b870b470b740b7a6b0757584b05276804280ba40b7408740b7a6b485b0945084b7814081b85142314031ba40b485b185b0947184b754b89194815481438190815081 box29675_13_gram23_run0_eq (box29675_13_gram23_run32_eq)

def box29675_13_gram23 : Tree 12 := .close 36 0xb27442b0b280b870b470b740b7a6b0757584b05276804280ba40b7408740b7a6b485b0945084b7814081b85142314031ba40b485b185b0947184b754b89194815481438190815081
private theorem box29675_13_gram23_checked : box29675_13_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram23_run (by decide +kernel)

private def box29675_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram22_right.bind (run row29675Orientation.signs 29 0x412042b7b7a6b742b781b26176217680ba408740b485b0946184b79297829082647271626432613254819281428140814251b821328021808310))).map Grid.toRows)
private def box29675_13_gram24_run0 : Option (Grid 12) := box29675_13_gram24_run0Rows.map Grid.ofRows
private theorem box29675_13_gram24_run0_eq : (box29675_13_gram22_right.bind (run row29675Orientation.signs 29 0x412042b7b7a6b742b781b26176217680ba408740b485b0946184b79297829082647271626432613254819281428140814251b821328021808310)) = box29675_13_gram24_run0 := by decide +kernel

private theorem box29675_13_gram24_run : box29675_13_gram22_right.bind (run row29675Orientation.signs 29 0x412042b7b7a6b742b781b26176217680ba408740b485b0946184b79297829082647271626432613254819281428140814251b821328021808310) = box29675_13_gram24_run0 :=
  box29675_13_gram24_run0_eq

def box29675_13_gram24 : Tree 12 := .close 29 0x412042b7b7a6b742b781b26176217680ba408740b485b0946184b79297829082647271626432613254819281428140814251b821328021808310
private theorem box29675_13_gram24_checked : box29675_13_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram24_run (by decide +kernel)

def box29675_13_gram22 : Tree 12 := .split 10 0x8740403176802130758460824381328087408310 1 8 (-86757793902773) box29675_13_gram23 box29675_13_gram24
private theorem box29675_13_gram22_checked : box29675_13_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram22_run box29675_13_gram22_left_eq box29675_13_gram22_right_eq box29675_13_gram23_checked box29675_13_gram24_checked

private def box29675_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram21_right.bind (run row29675Orientation.signs 13 0xb7a0ba40a4708740b09440317184438190816380328087408310))).map Grid.toRows)
private def box29675_13_gram25_run0 : Option (Grid 12) := box29675_13_gram25_run0Rows.map Grid.ofRows
private theorem box29675_13_gram25_run0_eq : (box29675_13_gram21_right.bind (run row29675Orientation.signs 13 0xb7a0ba40a4708740b09440317184438190816380328087408310)) = box29675_13_gram25_run0 := by decide +kernel

private theorem box29675_13_gram25_run : box29675_13_gram21_right.bind (run row29675Orientation.signs 13 0xb7a0ba40a4708740b09440317184438190816380328087408310) = box29675_13_gram25_run0 :=
  box29675_13_gram25_run0_eq

private def box29675_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram25_run0 0 0 1 8 (-86757793902773) false).map Grid.toRows)
private def box29675_13_gram25_left : Option (Grid 12) := box29675_13_gram25_leftRows.map Grid.ofRows
private theorem box29675_13_gram25_left_eq : splitChild? row29675Orientation.signs box29675_13_gram25_run0 0 0 1 8 (-86757793902773) false = box29675_13_gram25_left := by decide +kernel

private def box29675_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram25_run0 0 0 1 8 (-86757793902773) true).map Grid.toRows)
private def box29675_13_gram25_right : Option (Grid 12) := box29675_13_gram25_rightRows.map Grid.ofRows
private theorem box29675_13_gram25_right_eq : splitChild? row29675Orientation.signs box29675_13_gram25_run0 0 0 1 8 (-86757793902773) true = box29675_13_gram25_right := by decide +kernel

private def box29675_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram25_left.bind (run row29675Orientation.signs 32 0xb275b27475b042b0b4a0b250b740b7a6b0757584b052503176804280a470b7408740b7a6b485b8515341423140317680b1856093b891b78196815481438190815081b85121808310))).map Grid.toRows)
private def box29675_13_gram26_run0 : Option (Grid 12) := box29675_13_gram26_run0Rows.map Grid.ofRows
private theorem box29675_13_gram26_run0_eq : (box29675_13_gram25_left.bind (run row29675Orientation.signs 32 0xb275b27475b042b0b4a0b250b740b7a6b0757584b052503176804280a470b7408740b7a6b485b8515341423140317680b1856093b891b78196815481438190815081b85121808310)) = box29675_13_gram26_run0 := by decide +kernel

private def box29675_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram26_run0.bind (run row29675Orientation.signs 4 0xb275b27475b042b0))).map Grid.toRows)
private def box29675_13_gram26_run32 : Option (Grid 12) := box29675_13_gram26_run32Rows.map Grid.ofRows
private theorem box29675_13_gram26_run32_eq : (box29675_13_gram26_run0.bind (run row29675Orientation.signs 4 0xb275b27475b042b0)) = box29675_13_gram26_run32 := by decide +kernel

private theorem box29675_13_gram26_run : box29675_13_gram25_left.bind (run row29675Orientation.signs 36 0xb275b27475b042b0b4a0b250b740b7a6b0757584b052503176804280a470b7408740b7a6b485b8515341423140317680b1856093b891b78196815481438190815081b85121808310) = box29675_13_gram26_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0xb275b27475b042b0b4a0b250b740b7a6b0757584b052503176804280a470b7408740b7a6b485b8515341423140317680b1856093b891b78196815481438190815081b85121808310 box29675_13_gram26_run0_eq (box29675_13_gram26_run32_eq)

def box29675_13_gram26 : Tree 12 := .close 36 0xb275b27475b042b0b4a0b250b740b7a6b0757584b052503176804280a470b7408740b7a6b485b8515341423140317680b1856093b891b78196815481438190815081b85121808310
private theorem box29675_13_gram26_checked : box29675_13_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram26_run (by decide +kernel)

private def box29675_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram25_right.bind (run row29675Orientation.signs 25 0xb7a67680609396b4b470b7a664726432968176804280a4708740425353414031b750b4857584b7819481548143815081b851))).map Grid.toRows)
private def box29675_13_gram27_run0 : Option (Grid 12) := box29675_13_gram27_run0Rows.map Grid.ofRows
private theorem box29675_13_gram27_run0_eq : (box29675_13_gram25_right.bind (run row29675Orientation.signs 25 0xb7a67680609396b4b470b7a664726432968176804280a4708740425353414031b750b4857584b7819481548143815081b851)) = box29675_13_gram27_run0 := by decide +kernel

private theorem box29675_13_gram27_run : box29675_13_gram25_right.bind (run row29675Orientation.signs 25 0xb7a67680609396b4b470b7a664726432968176804280a4708740425353414031b750b4857584b7819481548143815081b851) = box29675_13_gram27_run0 :=
  box29675_13_gram27_run0_eq

private def box29675_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram27_run0 0 0 0 8 (110550875004739) false).map Grid.toRows)
private def box29675_13_gram27_left : Option (Grid 12) := box29675_13_gram27_leftRows.map Grid.ofRows
private theorem box29675_13_gram27_left_eq : splitChild? row29675Orientation.signs box29675_13_gram27_run0 0 0 0 8 (110550875004739) false = box29675_13_gram27_left := by decide +kernel

private def box29675_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram27_run0 0 0 0 8 (110550875004739) true).map Grid.toRows)
private def box29675_13_gram27_right : Option (Grid 12) := box29675_13_gram27_rightRows.map Grid.ofRows
private theorem box29675_13_gram27_right_eq : splitChild? row29675Orientation.signs box29675_13_gram27_run0 0 0 0 8 (110550875004739) true = box29675_13_gram27_right := by decide +kernel

private def box29675_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram27_left.bind (run row29675Orientation.signs 24 0x5174715475b271b25281b271b2802180b870b74087402130b7a6b175b075b09475847184408176803280b74087408310))).map Grid.toRows)
private def box29675_13_gram28_run0 : Option (Grid 12) := box29675_13_gram28_run0Rows.map Grid.ofRows
private theorem box29675_13_gram28_run0_eq : (box29675_13_gram27_left.bind (run row29675Orientation.signs 24 0x5174715475b271b25281b271b2802180b870b74087402130b7a6b175b075b09475847184408176803280b74087408310)) = box29675_13_gram28_run0 := by decide +kernel

private theorem box29675_13_gram28_run : box29675_13_gram27_left.bind (run row29675Orientation.signs 24 0x5174715475b271b25281b271b2802180b870b74087402130b7a6b175b075b09475847184408176803280b74087408310) = box29675_13_gram28_run0 :=
  box29675_13_gram28_run0_eq

def box29675_13_gram28 : Tree 12 := .close 24 0x5174715475b271b25281b271b2802180b870b74087402130b7a6b175b075b09475847184408176803280b74087408310
private theorem box29675_13_gram28_checked : box29675_13_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram27_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram28_run (by decide +kernel)

private def box29675_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram27_right.bind (run row29675Orientation.signs 32 0x21b6b275b1757584718461842184867275b0768064804280b740874064a7b7a6b485528360b2b052b851534150414031a4b07680b175b075b0947584718452836183b152643260324381908150813280218087408310))).map Grid.toRows)
private def box29675_13_gram29_run0 : Option (Grid 12) := box29675_13_gram29_run0Rows.map Grid.ofRows
private theorem box29675_13_gram29_run0_eq : (box29675_13_gram27_right.bind (run row29675Orientation.signs 32 0x21b6b275b1757584718461842184867275b0768064804280b740874064a7b7a6b485528360b2b052b851534150414031a4b07680b175b075b0947584718452836183b152643260324381908150813280218087408310)) = box29675_13_gram29_run0 := by decide +kernel

private def box29675_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram29_run0.bind (run row29675Orientation.signs 11 0x21b6b275b1757584718461842184867275b076806480))).map Grid.toRows)
private def box29675_13_gram29_run32 : Option (Grid 12) := box29675_13_gram29_run32Rows.map Grid.ofRows
private theorem box29675_13_gram29_run32_eq : (box29675_13_gram29_run0.bind (run row29675Orientation.signs 11 0x21b6b275b1757584718461842184867275b076806480)) = box29675_13_gram29_run32 := by decide +kernel

private theorem box29675_13_gram29_run : box29675_13_gram27_right.bind (run row29675Orientation.signs 43 0x21b6b275b1757584718461842184867275b0768064804280b740874064a7b7a6b485528360b2b052b851534150414031a4b07680b175b075b0947584718452836183b152643260324381908150813280218087408310) = box29675_13_gram29_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0x21b6b275b1757584718461842184867275b0768064804280b740874064a7b7a6b485528360b2b052b851534150414031a4b07680b175b075b0947584718452836183b152643260324381908150813280218087408310 box29675_13_gram29_run0_eq (box29675_13_gram29_run32_eq)

def box29675_13_gram29 : Tree 12 := .close 43 0x21b6b275b1757584718461842184867275b0768064804280b740874064a7b7a6b485528360b2b052b851534150414031a4b07680b175b075b0947584718452836183b152643260324381908150813280218087408310
private theorem box29675_13_gram29_checked : box29675_13_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram29_run (by decide +kernel)

def box29675_13_gram27 : Tree 12 := .split 25 0xb7a67680609396b4b470b7a664726432968176804280a4708740425353414031b750b4857584b7819481548143815081b851 0 8 (110550875004739) box29675_13_gram28 box29675_13_gram29
private theorem box29675_13_gram27_checked : box29675_13_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram27_run box29675_13_gram27_left_eq box29675_13_gram27_right_eq box29675_13_gram28_checked box29675_13_gram29_checked

def box29675_13_gram25 : Tree 12 := .split 13 0xb7a0ba40a4708740b09440317184438190816380328087408310 1 8 (-86757793902773) box29675_13_gram26 box29675_13_gram27
private theorem box29675_13_gram25_checked : box29675_13_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram25_run box29675_13_gram25_left_eq box29675_13_gram25_right_eq box29675_13_gram26_checked box29675_13_gram27_checked

def box29675_13_gram21 : Tree 12 := .split 8 0x4350b485b851b1857184b89154815081 0 8 (105293067480561) box29675_13_gram22 box29675_13_gram25
private theorem box29675_13_gram21_checked : box29675_13_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram21_run box29675_13_gram21_left_eq box29675_13_gram21_right_eq box29675_13_gram22_checked box29675_13_gram25_checked

private def box29675_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram20_right.bind (run row29675Orientation.signs 4 0x9541b48554815081))).map Grid.toRows)
private def box29675_13_gram30_run0 : Option (Grid 12) := box29675_13_gram30_run0Rows.map Grid.ofRows
private theorem box29675_13_gram30_run0_eq : (box29675_13_gram20_right.bind (run row29675Orientation.signs 4 0x9541b48554815081)) = box29675_13_gram30_run0 := by decide +kernel

private theorem box29675_13_gram30_run : box29675_13_gram20_right.bind (run row29675Orientation.signs 4 0x9541b48554815081) = box29675_13_gram30_run0 :=
  box29675_13_gram30_run0_eq

private def box29675_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram30_run0 0 0 0 8 (105293067480561) false).map Grid.toRows)
private def box29675_13_gram30_left : Option (Grid 12) := box29675_13_gram30_leftRows.map Grid.ofRows
private theorem box29675_13_gram30_left_eq : splitChild? row29675Orientation.signs box29675_13_gram30_run0 0 0 0 8 (105293067480561) false = box29675_13_gram30_left := by decide +kernel

private def box29675_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram30_run0 0 0 0 8 (105293067480561) true).map Grid.toRows)
private def box29675_13_gram30_right : Option (Grid 12) := box29675_13_gram30_rightRows.map Grid.ofRows
private theorem box29675_13_gram30_right_eq : splitChild? row29675Orientation.signs box29675_13_gram30_run0 0 0 0 8 (105293067480561) true = box29675_13_gram30_right := by decide +kernel

private def box29675_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram30_left.bind (run row29675Orientation.signs 32 0x52b6b275b750b7a675847680ba4087406084b79270826572647264329281528142815081978076802180a4704350874075402130b094758450849083425397824381408132808310))).map Grid.toRows)
private def box29675_13_gram31_run0 : Option (Grid 12) := box29675_13_gram31_run0Rows.map Grid.ofRows
private theorem box29675_13_gram31_run0_eq : (box29675_13_gram30_left.bind (run row29675Orientation.signs 32 0x52b6b275b750b7a675847680ba4087406084b79270826572647264329281528142815081978076802180a4704350874075402130b094758450849083425397824381408132808310)) = box29675_13_gram31_run0 := by decide +kernel

private def box29675_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram31_run0.bind (run row29675Orientation.signs 4 0x52b6b275b750b7a6))).map Grid.toRows)
private def box29675_13_gram31_run32 : Option (Grid 12) := box29675_13_gram31_run32Rows.map Grid.ofRows
private theorem box29675_13_gram31_run32_eq : (box29675_13_gram31_run0.bind (run row29675Orientation.signs 4 0x52b6b275b750b7a6)) = box29675_13_gram31_run32 := by decide +kernel

private theorem box29675_13_gram31_run : box29675_13_gram30_left.bind (run row29675Orientation.signs 36 0x52b6b275b750b7a675847680ba4087406084b79270826572647264329281528142815081978076802180a4704350874075402130b094758450849083425397824381408132808310) = box29675_13_gram31_run32 :=
  run_from_eq row29675Orientation.signs 32 4 0x52b6b275b750b7a675847680ba4087406084b79270826572647264329281528142815081978076802180a4704350874075402130b094758450849083425397824381408132808310 box29675_13_gram31_run0_eq (box29675_13_gram31_run32_eq)

def box29675_13_gram31 : Tree 12 := .close 36 0x52b6b275b750b7a675847680ba4087406084b79270826572647264329281528142815081978076802180a4704350874075402130b094758450849083425397824381408132808310
private theorem box29675_13_gram31_checked : box29675_13_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram31_run (by decide +kernel)

private def box29675_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram30_right.bind (run row29675Orientation.signs 8 0xa4708740403143504381908150818310))).map Grid.toRows)
private def box29675_13_gram32_run0 : Option (Grid 12) := box29675_13_gram32_run0Rows.map Grid.ofRows
private theorem box29675_13_gram32_run0_eq : (box29675_13_gram30_right.bind (run row29675Orientation.signs 8 0xa4708740403143504381908150818310)) = box29675_13_gram32_run0 := by decide +kernel

private theorem box29675_13_gram32_run : box29675_13_gram30_right.bind (run row29675Orientation.signs 8 0xa4708740403143504381908150818310) = box29675_13_gram32_run0 :=
  box29675_13_gram32_run0_eq

private def box29675_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram32_run0 0 0 1 8 (-76016793575419) false).map Grid.toRows)
private def box29675_13_gram32_left : Option (Grid 12) := box29675_13_gram32_leftRows.map Grid.ofRows
private theorem box29675_13_gram32_left_eq : splitChild? row29675Orientation.signs box29675_13_gram32_run0 0 0 1 8 (-76016793575419) false = box29675_13_gram32_left := by decide +kernel

private def box29675_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_13_gram32_run0 0 0 1 8 (-76016793575419) true).map Grid.toRows)
private def box29675_13_gram32_right : Option (Grid 12) := box29675_13_gram32_rightRows.map Grid.ofRows
private theorem box29675_13_gram32_right_eq : splitChild? row29675Orientation.signs box29675_13_gram32_run0 0 0 1 8 (-76016793575419) true = box29675_13_gram32_right := by decide +kernel

private def box29675_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram32_left.bind (run row29675Orientation.signs 32 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572b052b78176804280a570a470ba4087407540b485b0945084b7544081b851a5414031b485b185758471844253a1436532b8919481548143819081508132808310))).map Grid.toRows)
private def box29675_13_gram33_run0 : Option (Grid 12) := box29675_13_gram33_run0Rows.map Grid.ofRows
private theorem box29675_13_gram33_run0_eq : (box29675_13_gram32_left.bind (run row29675Orientation.signs 32 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572b052b78176804280a570a470ba4087407540b485b0945084b7544081b851a5414031b485b185758471844253a1436532b8919481548143819081508132808310)) = box29675_13_gram33_run0 := by decide +kernel

private def box29675_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram33_run0.bind (run row29675Orientation.signs 32 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572))).map Grid.toRows)
private def box29675_13_gram33_run32 : Option (Grid 12) := box29675_13_gram33_run32Rows.map Grid.ofRows
private theorem box29675_13_gram33_run32_eq : (box29675_13_gram33_run0.bind (run row29675Orientation.signs 32 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572)) = box29675_13_gram33_run32 := by decide +kernel

private def box29675_13_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram33_run32.bind (run row29675Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29675_13_gram33_run64 : Option (Grid 12) := box29675_13_gram33_run64Rows.map Grid.ofRows
private theorem box29675_13_gram33_run64_eq : (box29675_13_gram33_run32.bind (run row29675Orientation.signs 1 0x4120)) = box29675_13_gram33_run64 := by decide +kernel

private theorem box29675_13_gram33_run : box29675_13_gram32_left.bind (run row29675Orientation.signs 65 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572b052b78176804280a570a470ba4087407540b485b0945084b7544081b851a5414031b485b185758471844253a1436532b8919481548143819081508132808310) = box29675_13_gram33_run64 :=
  run_from_eq row29675Orientation.signs 32 33 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572b052b78176804280a570a470ba4087407540b485b0945084b7544081b851a5414031b485b185758471844253a1436532b8919481548143819081508132808310 box29675_13_gram33_run0_eq (run_from_eq row29675Orientation.signs 32 1 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572 box29675_13_gram33_run32_eq (box29675_13_gram33_run64_eq))

def box29675_13_gram33 : Tree 12 := .close 65 0x412042b7b7a6b485b27576a2b891b870b250b740a275b175b075b740a5b6b7a6b48576a2b851b051ba40a275b17575847184b7408740a540a5b6b7a6a25370826572b052b78176804280a570a470ba4087407540b485b0945084b7544081b851a5414031b485b185758471844253a1436532b8919481548143819081508132808310
private theorem box29675_13_gram33_checked : box29675_13_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_13_gram33_run (by decide +kernel)

private def box29675_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram32_right.bind (run row29675Orientation.signs 32 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b75073508740a540a5b6b7a6b0947584708265725281508176802180a470ba40a9409740874075402130b485b09475845084658390839782958194815481408132808310))).map Grid.toRows)
private def box29675_13_gram34_run0 : Option (Grid 12) := box29675_13_gram34_run0Rows.map Grid.ofRows
private theorem box29675_13_gram34_run0_eq : (box29675_13_gram32_right.bind (run row29675Orientation.signs 32 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b75073508740a540a5b6b7a6b0947584708265725281508176802180a470ba40a9409740874075402130b485b09475845084658390839782958194815481408132808310)) = box29675_13_gram34_run0 := by decide +kernel

private def box29675_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram34_run0.bind (run row29675Orientation.signs 19 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b7507350))).map Grid.toRows)
private def box29675_13_gram34_run32 : Option (Grid 12) := box29675_13_gram34_run32Rows.map Grid.ofRows
private theorem box29675_13_gram34_run32_eq : (box29675_13_gram34_run0.bind (run row29675Orientation.signs 19 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b7507350)) = box29675_13_gram34_run32 := by decide +kernel

private theorem box29675_13_gram34_run : box29675_13_gram32_right.bind (run row29675Orientation.signs 51 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b75073508740a540a5b6b7a6b0947584708265725281508176802180a470ba40a9409740874075402130b485b09475845084658390839782958194815481408132808310) = box29675_13_gram34_run32 :=
  run_from_eq row29675Orientation.signs 32 19 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b75073508740a540a5b6b7a6b0947584708265725281508176802180a470ba40a9409740874075402130b485b09475845084658390839782958194815481408132808310 box29675_13_gram34_run0_eq (box29675_13_gram34_run32_eq)

def box29675_13_gram34 : Tree 12 := .close 51 0x549194519450913095b790b7b7a697b576a5b075b094758497a373527680b470ba50b75073508740a540a5b6b7a6b0947584708265725281508176802180a470ba40a9409740874075402130b485b09475845084658390839782958194815481408132808310
private theorem box29675_13_gram34_checked : box29675_13_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram34_run (by decide +kernel)

def box29675_13_gram32 : Tree 12 := .split 8 0xa4708740403143504381908150818310 1 8 (-76016793575419) box29675_13_gram33 box29675_13_gram34
private theorem box29675_13_gram32_checked : box29675_13_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram32_run box29675_13_gram32_left_eq box29675_13_gram32_right_eq box29675_13_gram33_checked box29675_13_gram34_checked

def box29675_13_gram30 : Tree 12 := .split 4 0x9541b48554815081 0 8 (105293067480561) box29675_13_gram31 box29675_13_gram32
private theorem box29675_13_gram30_checked : box29675_13_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram30_run box29675_13_gram30_left_eq box29675_13_gram30_right_eq box29675_13_gram31_checked box29675_13_gram32_checked

def box29675_13_gram20 : Tree 12 := .split 2 0x90818740 1 8 (-81387293739096) box29675_13_gram21 box29675_13_gram30
private theorem box29675_13_gram20_checked : box29675_13_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram20_run box29675_13_gram20_left_eq box29675_13_gram20_right_eq box29675_13_gram21_checked box29675_13_gram30_checked

def box29675_13_gram16 : Tree 12 := .split 0 0x0 0 8 (94777452432205) box29675_13_gram17 box29675_13_gram20
private theorem box29675_13_gram16_checked : box29675_13_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram16_run box29675_13_gram16_left_eq box29675_13_gram16_right_eq box29675_13_gram17_checked box29675_13_gram20_checked

def box29675_13_gram6 : Tree 12 := .split 0 0x0 1 8 (-92128294066449) box29675_13_gram7 box29675_13_gram16
private theorem box29675_13_gram6_checked : box29675_13_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_13_gram6_run box29675_13_gram6_left_eq box29675_13_gram6_right_eq box29675_13_gram7_checked box29675_13_gram16_checked

def box29675_13_gram4 : Tree 12 := .split 3 0x6182b8919281 0 8 (73746222335493) box29675_13_gram5 box29675_13_gram6
private theorem box29675_13_gram4_checked : box29675_13_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram4_run box29675_13_gram4_left_eq box29675_13_gram4_right_eq box29675_13_gram5_checked box29675_13_gram6_checked

private def box29675_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_13_gram3_right.bind (run row29675Orientation.signs 2 0x51845481))).map Grid.toRows)
private def box29675_13_gram35_run0 : Option (Grid 12) := box29675_13_gram35_run0Rows.map Grid.ofRows
private theorem box29675_13_gram35_run0_eq : (box29675_13_gram3_right.bind (run row29675Orientation.signs 2 0x51845481)) = box29675_13_gram35_run0 := by decide +kernel

private theorem box29675_13_gram35_run : box29675_13_gram3_right.bind (run row29675Orientation.signs 2 0x51845481) = box29675_13_gram35_run0 :=
  box29675_13_gram35_run0_eq

def box29675_13_gram35 : Tree 12 := .close 2 0x51845481
private theorem box29675_13_gram35_checked : box29675_13_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_13_gram35_run (by decide +kernel)

def box29675_13_gram3 : Tree 12 := .split 1 0x6082 1 8 (-70646293411742) box29675_13_gram4 box29675_13_gram35
theorem box29675_13_gram3_checked : box29675_13_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_13_gram3_run box29675_13_gram3_left_eq box29675_13_gram3_right_eq box29675_13_gram4_checked box29675_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
