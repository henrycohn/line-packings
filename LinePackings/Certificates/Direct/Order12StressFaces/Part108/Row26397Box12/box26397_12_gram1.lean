module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box12.Bounds

/-! # Gram checks for row 26397 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26397_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram0_left.bind (run row26397Orientation.signs 1 0xa784))).map Grid.toRows)
private def box26397_12_gram1_run0 : Option (Grid 12) := box26397_12_gram1_run0Rows.map Grid.ofRows
private theorem box26397_12_gram1_run0_eq : (box26397_12_gram0_left.bind (run row26397Orientation.signs 1 0xa784)) = box26397_12_gram1_run0 := by decide +kernel

private theorem box26397_12_gram1_run : box26397_12_gram0_left.bind (run row26397Orientation.signs 1 0xa784) = box26397_12_gram1_run0 :=
  box26397_12_gram1_run0_eq

private def box26397_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram1_run0 0 0 2 4 (-105930352600688) false).map Grid.toRows)
private def box26397_12_gram1_left : Option (Grid 12) := box26397_12_gram1_leftRows.map Grid.ofRows
private theorem box26397_12_gram1_left_eq : splitChild? row26397Orientation.signs box26397_12_gram1_run0 0 0 2 4 (-105930352600688) false = box26397_12_gram1_left := by decide +kernel

private def box26397_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram1_run0 0 0 2 4 (-105930352600688) true).map Grid.toRows)
private def box26397_12_gram1_right : Option (Grid 12) := box26397_12_gram1_rightRows.map Grid.ofRows
private theorem box26397_12_gram1_right_eq : splitChild? row26397Orientation.signs box26397_12_gram1_run0 0 0 2 4 (-105930352600688) true = box26397_12_gram1_right := by decide +kernel

private def box26397_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram1_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_12_gram2_run0 : Option (Grid 12) := box26397_12_gram2_run0Rows.map Grid.ofRows
private theorem box26397_12_gram2_run0_eq : (box26397_12_gram1_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_12_gram2_run0 := by decide +kernel

private theorem box26397_12_gram2_run : box26397_12_gram1_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_12_gram2_run0 :=
  box26397_12_gram2_run0_eq

private def box26397_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram2_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box26397_12_gram2_left : Option (Grid 12) := box26397_12_gram2_leftRows.map Grid.ofRows
private theorem box26397_12_gram2_left_eq : splitChild? row26397Orientation.signs box26397_12_gram2_run0 0 0 4 7 (-163089952817595) false = box26397_12_gram2_left := by decide +kernel

private def box26397_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram2_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box26397_12_gram2_right : Option (Grid 12) := box26397_12_gram2_rightRows.map Grid.ofRows
private theorem box26397_12_gram2_right_eq : splitChild? row26397Orientation.signs box26397_12_gram2_run0 0 0 4 7 (-163089952817595) true = box26397_12_gram2_right := by decide +kernel

private def box26397_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram2_left.bind (run row26397Orientation.signs 4 0x73a9a3977394a784))).map Grid.toRows)
private def box26397_12_gram3_run0 : Option (Grid 12) := box26397_12_gram3_run0Rows.map Grid.ofRows
private theorem box26397_12_gram3_run0_eq : (box26397_12_gram2_left.bind (run row26397Orientation.signs 4 0x73a9a3977394a784)) = box26397_12_gram3_run0 := by decide +kernel

private theorem box26397_12_gram3_run : box26397_12_gram2_left.bind (run row26397Orientation.signs 4 0x73a9a3977394a784) = box26397_12_gram3_run0 :=
  box26397_12_gram3_run0_eq

def box26397_12_gram3 : Tree 12 := .close 4 0x73a9a3977394a784
private theorem box26397_12_gram3_checked : box26397_12_gram3.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram3_run (by decide +kernel)

private theorem box26397_12_gram4_run : box26397_12_gram2_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram2_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram2_right

private def box26397_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram2_right 0 0 2 4 (-138434504506736) false).map Grid.toRows)
private def box26397_12_gram4_left : Option (Grid 12) := box26397_12_gram4_leftRows.map Grid.ofRows
private theorem box26397_12_gram4_left_eq : splitChild? row26397Orientation.signs box26397_12_gram2_right 0 0 2 4 (-138434504506736) false = box26397_12_gram4_left := by decide +kernel

private def box26397_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram2_right 0 0 2 4 (-138434504506736) true).map Grid.toRows)
private def box26397_12_gram4_right : Option (Grid 12) := box26397_12_gram4_rightRows.map Grid.ofRows
private theorem box26397_12_gram4_right_eq : splitChild? row26397Orientation.signs box26397_12_gram2_right 0 0 2 4 (-138434504506736) true = box26397_12_gram4_right := by decide +kernel

private def box26397_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram4_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_12_gram5_run0 : Option (Grid 12) := box26397_12_gram5_run0Rows.map Grid.ofRows
private theorem box26397_12_gram5_run0_eq : (box26397_12_gram4_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_12_gram5_run0 := by decide +kernel

private theorem box26397_12_gram5_run : box26397_12_gram4_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_12_gram5_run0 :=
  box26397_12_gram5_run0_eq

def box26397_12_gram5 : Tree 12 := .close 1 0x4120
private theorem box26397_12_gram5_checked : box26397_12_gram5.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram5_run (by decide +kernel)

private def box26397_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram4_right.bind (run row26397Orientation.signs 7 0x5293913263406394967492747642))).map Grid.toRows)
private def box26397_12_gram6_run0 : Option (Grid 12) := box26397_12_gram6_run0Rows.map Grid.ofRows
private theorem box26397_12_gram6_run0_eq : (box26397_12_gram4_right.bind (run row26397Orientation.signs 7 0x5293913263406394967492747642)) = box26397_12_gram6_run0 := by decide +kernel

private theorem box26397_12_gram6_run : box26397_12_gram4_right.bind (run row26397Orientation.signs 7 0x5293913263406394967492747642) = box26397_12_gram6_run0 :=
  box26397_12_gram6_run0_eq

private def box26397_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram6_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box26397_12_gram6_left : Option (Grid 12) := box26397_12_gram6_leftRows.map Grid.ofRows
private theorem box26397_12_gram6_left_eq : splitChild? row26397Orientation.signs box26397_12_gram6_run0 0 0 4 7 (-140339654262072) false = box26397_12_gram6_left := by decide +kernel

private def box26397_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram6_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box26397_12_gram6_right : Option (Grid 12) := box26397_12_gram6_rightRows.map Grid.ofRows
private theorem box26397_12_gram6_right_eq : splitChild? row26397Orientation.signs box26397_12_gram6_run0 0 0 4 7 (-140339654262072) true = box26397_12_gram6_right := by decide +kernel

private def box26397_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram6_left.bind (run row26397Orientation.signs 32 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73543291328471634075a9b487b3876394329471946094a78496749274736471647642))).map Grid.toRows)
private def box26397_12_gram7_run0 : Option (Grid 12) := box26397_12_gram7_run0Rows.map Grid.ofRows
private theorem box26397_12_gram7_run0_eq : (box26397_12_gram6_left.bind (run row26397Orientation.signs 32 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73543291328471634075a9b487b3876394329471946094a78496749274736471647642)) = box26397_12_gram7_run0 := by decide +kernel

private def box26397_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram7_run0.bind (run row26397Orientation.signs 30 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a143))).map Grid.toRows)
private def box26397_12_gram7_run32 : Option (Grid 12) := box26397_12_gram7_run32Rows.map Grid.ofRows
private theorem box26397_12_gram7_run32_eq : (box26397_12_gram7_run0.bind (run row26397Orientation.signs 30 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a143)) = box26397_12_gram7_run32 := by decide +kernel

private theorem box26397_12_gram7_run : box26397_12_gram6_left.bind (run row26397Orientation.signs 62 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73543291328471634075a9b487b3876394329471946094a78496749274736471647642) = box26397_12_gram7_run32 :=
  run_from_eq row26397Orientation.signs 32 30 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73543291328471634075a9b487b3876394329471946094a78496749274736471647642 box26397_12_gram7_run0_eq (box26397_12_gram7_run32_eq)

def box26397_12_gram7 : Tree 12 := .close 62 0xb2a5a2b4ba84b264a2735273a253b462b27171b8b7a8b4a873a8a497b1a5847585a43294ba8475848574b26475a3a7935293ba73a27392732173a1437132b471b4a873a854b7a4978475b175719475848574736475a3a793ba73543291328471634075a9b487b3876394329471946094a78496749274736471647642
private theorem box26397_12_gram7_checked : box26397_12_gram7.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram7_run (by decide +kernel)

private def box26397_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram6_right.bind (run row26397Orientation.signs 22 0x9140917471329041b387719470947184b964736490429132b471847163406394719460949674927471647642))).map Grid.toRows)
private def box26397_12_gram8_run0 : Option (Grid 12) := box26397_12_gram8_run0Rows.map Grid.ofRows
private theorem box26397_12_gram8_run0_eq : (box26397_12_gram6_right.bind (run row26397Orientation.signs 22 0x9140917471329041b387719470947184b964736490429132b471847163406394719460949674927471647642)) = box26397_12_gram8_run0 := by decide +kernel

private theorem box26397_12_gram8_run : box26397_12_gram6_right.bind (run row26397Orientation.signs 22 0x9140917471329041b387719470947184b964736490429132b471847163406394719460949674927471647642) = box26397_12_gram8_run0 :=
  box26397_12_gram8_run0_eq

private def box26397_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram8_run0 0 0 2 4 (-122182428553712) false).map Grid.toRows)
private def box26397_12_gram8_left : Option (Grid 12) := box26397_12_gram8_leftRows.map Grid.ofRows
private theorem box26397_12_gram8_left_eq : splitChild? row26397Orientation.signs box26397_12_gram8_run0 0 0 2 4 (-122182428553712) false = box26397_12_gram8_left := by decide +kernel

private def box26397_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram8_run0 0 0 2 4 (-122182428553712) true).map Grid.toRows)
private def box26397_12_gram8_right : Option (Grid 12) := box26397_12_gram8_rightRows.map Grid.ofRows
private theorem box26397_12_gram8_right_eq : splitChild? row26397Orientation.signs box26397_12_gram8_run0 0 0 2 4 (-122182428553712) true = box26397_12_gram8_right := by decide +kernel

private def box26397_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram8_left.bind (run row26397Orientation.signs 32 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253607290427132b2718271b051b960954093405410639432942194709460949674927473645293b0935093b96276429042704254327132b271a240924032402140))).map Grid.toRows)
private def box26397_12_gram9_run0 : Option (Grid 12) := box26397_12_gram9_run0Rows.map Grid.ofRows
private theorem box26397_12_gram9_run0_eq : (box26397_12_gram8_left.bind (run row26397Orientation.signs 32 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253607290427132b2718271b051b960954093405410639432942194709460949674927473645293b0935093b96276429042704254327132b271a240924032402140)) = box26397_12_gram9_run0 := by decide +kernel

private def box26397_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram9_run0.bind (run row26397Orientation.signs 32 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253))).map Grid.toRows)
private def box26397_12_gram9_run32 : Option (Grid 12) := box26397_12_gram9_run32Rows.map Grid.ofRows
private theorem box26397_12_gram9_run32_eq : (box26397_12_gram9_run0.bind (run row26397Orientation.signs 32 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253)) = box26397_12_gram9_run32 := by decide +kernel

private def box26397_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram9_run32.bind (run row26397Orientation.signs 5 0x21b5b26452a3a293a253))).map Grid.toRows)
private def box26397_12_gram9_run64 : Option (Grid 12) := box26397_12_gram9_run64Rows.map Grid.ofRows
private theorem box26397_12_gram9_run64_eq : (box26397_12_gram9_run32.bind (run row26397Orientation.signs 5 0x21b5b26452a3a293a253)) = box26397_12_gram9_run64 := by decide +kernel

private theorem box26397_12_gram9_run : box26397_12_gram8_left.bind (run row26397Orientation.signs 69 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253607290427132b2718271b051b960954093405410639432942194709460949674927473645293b0935093b96276429042704254327132b271a240924032402140) = box26397_12_gram9_run64 :=
  run_from_eq row26397Orientation.signs 32 37 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253607290427132b2718271b051b960954093405410639432942194709460949674927473645293b0935093b96276429042704254327132b271a240924032402140 box26397_12_gram9_run0_eq (run_from_eq row26397Orientation.signs 32 5 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253 box26397_12_gram9_run32_eq (box26397_12_gram9_run64_eq))

def box26397_12_gram9 : Tree 12 := .close 69 0x21b5b26452a3a293a253b462b271b261a3b8b7a8ba97b497b396b976b9a5b1a53294a793a132b781b321b96096409540934063405410ba97b387b9a5a2935093b283b083ba738073a253607290427132b2718271b051b960954093405410639432942194709460949674927473645293b0935093b96276429042704254327132b271a240924032402140
private theorem box26397_12_gram9_checked : box26397_12_gram9.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram9_run (by decide +kernel)

private def box26397_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram8_right.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021b960b4606340324061403210ba97b387b9a573645293b083ba738073904260429532b960634021403210b3872194967492747364b08380736072764290427042))).map Grid.toRows)
private def box26397_12_gram10_run0 : Option (Grid 12) := box26397_12_gram10_run0Rows.map Grid.ofRows
private theorem box26397_12_gram10_run0_eq : (box26397_12_gram8_right.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021b960b4606340324061403210ba97b387b9a573645293b083ba738073904260429532b960634021403210b3872194967492747364b08380736072764290427042)) = box26397_12_gram10_run0 := by decide +kernel

private def box26397_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram10_run0.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021))).map Grid.toRows)
private def box26397_12_gram10_run32 : Option (Grid 12) := box26397_12_gram10_run32Rows.map Grid.ofRows
private theorem box26397_12_gram10_run32_eq : (box26397_12_gram10_run0.bind (run row26397Orientation.signs 32 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021)) = box26397_12_gram10_run32 := by decide +kernel

private def box26397_12_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram10_run32.bind (run row26397Orientation.signs 6 0xa096a6b590b4a0949674a054))).map Grid.toRows)
private def box26397_12_gram10_run64 : Option (Grid 12) := box26397_12_gram10_run64Rows.map Grid.ofRows
private theorem box26397_12_gram10_run64_eq : (box26397_12_gram10_run32.bind (run row26397Orientation.signs 6 0xa096a6b590b4a0949674a054)) = box26397_12_gram10_run64 := by decide +kernel

private theorem box26397_12_gram10_run : box26397_12_gram8_right.bind (run row26397Orientation.signs 70 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021b960b4606340324061403210ba97b387b9a573645293b083ba738073904260429532b960634021403210b3872194967492747364b08380736072764290427042) = box26397_12_gram10_run64 :=
  run_from_eq row26397Orientation.signs 32 38 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021b960b4606340324061403210ba97b387b9a573645293b083ba738073904260429532b960634021403210b3872194967492747364b08380736072764290427042 box26397_12_gram10_run0_eq (run_from_eq row26397Orientation.signs 32 6 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021 box26397_12_gram10_run32_eq (box26397_12_gram10_run64_eq))

def box26397_12_gram10 : Tree 12 := .close 70 0xa096a6b590b4a0949674a05465b150b1b14074b9a4b884b7ba97b497a497b096b476b9a5b064a793a04295325432b7a8ba97b497b476b9a57364a7936593a2935293a253b043934295325021b960b4606340324061403210ba97b387b9a573645293b083ba738073904260429532b960634021403210b3872194967492747364b08380736072764290427042
private theorem box26397_12_gram10_checked : box26397_12_gram10.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram10_run (by decide +kernel)

def box26397_12_gram8 : Tree 12 := .split 22 0x9140917471329041b387719470947184b964736490429132b471847163406394719460949674927471647642 2 4 (-122182428553712) box26397_12_gram9 box26397_12_gram10
private theorem box26397_12_gram8_checked : box26397_12_gram8.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram8_run box26397_12_gram8_left_eq box26397_12_gram8_right_eq box26397_12_gram9_checked box26397_12_gram10_checked

def box26397_12_gram6 : Tree 12 := .split 7 0x5293913263406394967492747642 4 7 (-140339654262072) box26397_12_gram7 box26397_12_gram8
private theorem box26397_12_gram6_checked : box26397_12_gram6.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram6_run box26397_12_gram6_left_eq box26397_12_gram6_right_eq box26397_12_gram7_checked box26397_12_gram8_checked

def box26397_12_gram4 : Tree 12 := .split 0 0x0 2 4 (-138434504506736) box26397_12_gram5 box26397_12_gram6
private theorem box26397_12_gram4_checked : box26397_12_gram4.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram4_run box26397_12_gram4_left_eq box26397_12_gram4_right_eq box26397_12_gram5_checked box26397_12_gram6_checked

def box26397_12_gram2 : Tree 12 := .split 2 0x32402140 4 7 (-163089952817595) box26397_12_gram3 box26397_12_gram4
private theorem box26397_12_gram2_checked : box26397_12_gram2.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram2_run box26397_12_gram2_left_eq box26397_12_gram2_right_eq box26397_12_gram3_checked box26397_12_gram4_checked

private theorem box26397_12_gram11_run : box26397_12_gram1_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram1_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram1_right

private def box26397_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram1_right 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box26397_12_gram11_left : Option (Grid 12) := box26397_12_gram11_leftRows.map Grid.ofRows
private theorem box26397_12_gram11_left_eq : splitChild? row26397Orientation.signs box26397_12_gram1_right 0 0 4 7 (-163089952817595) false = box26397_12_gram11_left := by decide +kernel

private def box26397_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram1_right 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box26397_12_gram11_right : Option (Grid 12) := box26397_12_gram11_rightRows.map Grid.ofRows
private theorem box26397_12_gram11_right_eq : splitChild? row26397Orientation.signs box26397_12_gram1_right 0 0 4 7 (-163089952817595) true = box26397_12_gram11_right := by decide +kernel

private def box26397_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram11_left.bind (run row26397Orientation.signs 4 0x73a9a3977394a784))).map Grid.toRows)
private def box26397_12_gram12_run0 : Option (Grid 12) := box26397_12_gram12_run0Rows.map Grid.ofRows
private theorem box26397_12_gram12_run0_eq : (box26397_12_gram11_left.bind (run row26397Orientation.signs 4 0x73a9a3977394a784)) = box26397_12_gram12_run0 := by decide +kernel

private theorem box26397_12_gram12_run : box26397_12_gram11_left.bind (run row26397Orientation.signs 4 0x73a9a3977394a784) = box26397_12_gram12_run0 :=
  box26397_12_gram12_run0_eq

def box26397_12_gram12 : Tree 12 := .close 4 0x73a9a3977394a784
private theorem box26397_12_gram12_checked : box26397_12_gram12.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram12_run (by decide +kernel)

private theorem box26397_12_gram13_run : box26397_12_gram11_right.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram11_right :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram11_right

private def box26397_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram11_right 0 0 2 4 (-66259257042573) false).map Grid.toRows)
private def box26397_12_gram13_left : Option (Grid 12) := box26397_12_gram13_leftRows.map Grid.ofRows
private theorem box26397_12_gram13_left_eq : splitChild? row26397Orientation.signs box26397_12_gram11_right 0 0 2 4 (-66259257042573) false = box26397_12_gram13_left := by decide +kernel

private def box26397_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram11_right 0 0 2 4 (-66259257042573) true).map Grid.toRows)
private def box26397_12_gram13_right : Option (Grid 12) := box26397_12_gram13_rightRows.map Grid.ofRows
private theorem box26397_12_gram13_right_eq : splitChild? row26397Orientation.signs box26397_12_gram11_right 0 0 2 4 (-66259257042573) true = box26397_12_gram13_right := by decide +kernel

private theorem box26397_12_gram14_run : box26397_12_gram13_left.bind (run row26397Orientation.signs 0 0x0) = box26397_12_gram13_left :=
  run_from_zero row26397Orientation.signs 0 box26397_12_gram13_left

private def box26397_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram13_left 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box26397_12_gram14_left : Option (Grid 12) := box26397_12_gram14_leftRows.map Grid.ofRows
private theorem box26397_12_gram14_left_eq : splitChild? row26397Orientation.signs box26397_12_gram13_left 0 0 4 7 (-140339654262072) false = box26397_12_gram14_left := by decide +kernel

private def box26397_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram13_left 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box26397_12_gram14_right : Option (Grid 12) := box26397_12_gram14_rightRows.map Grid.ofRows
private theorem box26397_12_gram14_right_eq : splitChild? row26397Orientation.signs box26397_12_gram13_left 0 0 4 7 (-140339654262072) true = box26397_12_gram14_right := by decide +kernel

private def box26397_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram14_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460b4a8a4978475857475a3a793b083ba7380737364b471634060727042719470947584718491648472904275a954a9a497b487b38773946394a784967492747642))).map Grid.toRows)
private def box26397_12_gram15_run0 : Option (Grid 12) := box26397_12_gram15_run0Rows.map Grid.ofRows
private theorem box26397_12_gram15_run0_eq : (box26397_12_gram14_left.bind (run row26397Orientation.signs 32 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460b4a8a4978475857475a3a793b083ba7380737364b471634060727042719470947584718491648472904275a954a9a497b487b38773946394a784967492747642)) = box26397_12_gram15_run0 := by decide +kernel

private def box26397_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram15_run0.bind (run row26397Orientation.signs 10 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460))).map Grid.toRows)
private def box26397_12_gram15_run32 : Option (Grid 12) := box26397_12_gram15_run32Rows.map Grid.ofRows
private theorem box26397_12_gram15_run32_eq : (box26397_12_gram15_run0.bind (run row26397Orientation.signs 10 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460)) = box26397_12_gram15_run32 := by decide +kernel

private theorem box26397_12_gram15_run : box26397_12_gram14_left.bind (run row26397Orientation.signs 42 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460b4a8a4978475857475a3a793b083ba7380737364b471634060727042719470947584718491648472904275a954a9a497b487b38773946394a784967492747642) = box26397_12_gram15_run32 :=
  run_from_eq row26397Orientation.signs 32 10 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460b4a8a4978475857475a3a793b083ba7380737364b471634060727042719470947584718491648472904275a954a9a497b487b38773946394a784967492747642 box26397_12_gram15_run0_eq (box26397_12_gram15_run32_eq)

def box26397_12_gram15 : Tree 12 := .close 42 0x74a9a4b884b7b487b460b7a8ba84ba73b041b460b4a8a4978475857475a3a793b083ba7380737364b471634060727042719470947584718491648472904275a954a9a497b487b38773946394a784967492747642
private theorem box26397_12_gram15_checked : box26397_12_gram15.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram15_run (by decide +kernel)

private def box26397_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram14_right.bind (run row26397Orientation.signs 9 0x718484717194709491649042967492747642))).map Grid.toRows)
private def box26397_12_gram16_run0 : Option (Grid 12) := box26397_12_gram16_run0Rows.map Grid.ofRows
private theorem box26397_12_gram16_run0_eq : (box26397_12_gram14_right.bind (run row26397Orientation.signs 9 0x718484717194709491649042967492747642)) = box26397_12_gram16_run0 := by decide +kernel

private theorem box26397_12_gram16_run : box26397_12_gram14_right.bind (run row26397Orientation.signs 9 0x718484717194709491649042967492747642) = box26397_12_gram16_run0 :=
  box26397_12_gram16_run0_eq

private def box26397_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram16_run0 0 0 2 4 (-86094804821631) false).map Grid.toRows)
private def box26397_12_gram16_left : Option (Grid 12) := box26397_12_gram16_leftRows.map Grid.ofRows
private theorem box26397_12_gram16_left_eq : splitChild? row26397Orientation.signs box26397_12_gram16_run0 0 0 2 4 (-86094804821631) false = box26397_12_gram16_left := by decide +kernel

private def box26397_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram16_run0 0 0 2 4 (-86094804821631) true).map Grid.toRows)
private def box26397_12_gram16_right : Option (Grid 12) := box26397_12_gram16_rightRows.map Grid.ofRows
private theorem box26397_12_gram16_right_eq : splitChild? row26397Orientation.signs box26397_12_gram16_run0 0 0 2 4 (-86094804821631) true = box26397_12_gram16_right := by decide +kernel

private def box26397_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram16_left.bind (run row26397Orientation.signs 32 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273807395327532b061b96071609640634032406140214075a9b387219473643264916452939042604263406310a697329496749274b074b964607276427042b471))).map Grid.toRows)
private def box26397_12_gram17_run0 : Option (Grid 12) := box26397_12_gram17_run0Rows.map Grid.ofRows
private theorem box26397_12_gram17_run0_eq : (box26397_12_gram16_left.bind (run row26397Orientation.signs 32 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273807395327532b061b96071609640634032406140214075a9b387219473643264916452939042604263406310a697329496749274b074b964607276427042b471)) = box26397_12_gram17_run0 := by decide +kernel

private def box26397_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram17_run0.bind (run row26397Orientation.signs 32 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273))).map Grid.toRows)
private def box26397_12_gram17_run32 : Option (Grid 12) := box26397_12_gram17_run32Rows.map Grid.ofRows
private theorem box26397_12_gram17_run32_eq : (box26397_12_gram17_run0.bind (run row26397Orientation.signs 32 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273)) = box26397_12_gram17_run32 := by decide +kernel

private def box26397_12_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram17_run32.bind (run row26397Orientation.signs 31 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497))).map Grid.toRows)
private def box26397_12_gram17_run64 : Option (Grid 12) := box26397_12_gram17_run64Rows.map Grid.ofRows
private theorem box26397_12_gram17_run64_eq : (box26397_12_gram17_run32.bind (run row26397Orientation.signs 31 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497)) = box26397_12_gram17_run64 := by decide +kernel

private theorem box26397_12_gram17_run : box26397_12_gram16_left.bind (run row26397Orientation.signs 95 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273807395327532b061b96071609640634032406140214075a9b387219473643264916452939042604263406310a697329496749274b074b964607276427042b471) = box26397_12_gram17_run64 :=
  run_from_eq row26397Orientation.signs 32 63 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273807395327532b061b96071609640634032406140214075a9b387219473643264916452939042604263406310a697329496749274b074b964607276427042b471 box26397_12_gram17_run0_eq (run_from_eq row26397Orientation.signs 32 31 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273 box26397_12_gram17_run32_eq (box26397_12_gram17_run64_eq))

def box26397_12_gram17 : Tree 12 := .close 95 0xba90b960964090b6b9a5a06590b4a0949674b064a693a09390537642a0426042953265b150b16571b0414231b460b14021307120321075a9a4b890b7b497b096a6b5b9a5b064a793a293953275328432703265b1b051823165215021b960b46021303210ba97b497a497a2b5b9a5b1757364a79375935293b083ba738273807395327532b061b96071609640634032406140214075a9b387219473643264916452939042604263406310a697329496749274b074b964607276427042b471
private theorem box26397_12_gram17_checked : box26397_12_gram17.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram17_run (by decide +kernel)

private def box26397_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram16_right.bind (run row26397Orientation.signs 4 0x3120214021949274))).map Grid.toRows)
private def box26397_12_gram18_run0 : Option (Grid 12) := box26397_12_gram18_run0Rows.map Grid.ofRows
private theorem box26397_12_gram18_run0_eq : (box26397_12_gram16_right.bind (run row26397Orientation.signs 4 0x3120214021949274)) = box26397_12_gram18_run0 := by decide +kernel

private theorem box26397_12_gram18_run : box26397_12_gram16_right.bind (run row26397Orientation.signs 4 0x3120214021949274) = box26397_12_gram18_run0 :=
  box26397_12_gram18_run0_eq

def box26397_12_gram18 : Tree 12 := .close 4 0x3120214021949274
private theorem box26397_12_gram18_checked : box26397_12_gram18.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram18_run (by decide +kernel)

def box26397_12_gram16 : Tree 12 := .split 9 0x718484717194709491649042967492747642 2 4 (-86094804821631) box26397_12_gram17 box26397_12_gram18
private theorem box26397_12_gram16_checked : box26397_12_gram16.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram16_run box26397_12_gram16_left_eq box26397_12_gram16_right_eq box26397_12_gram17_checked box26397_12_gram18_checked

def box26397_12_gram14 : Tree 12 := .split 0 0x0 4 7 (-140339654262072) box26397_12_gram15 box26397_12_gram16
private theorem box26397_12_gram14_checked : box26397_12_gram14.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram14_run box26397_12_gram14_left_eq box26397_12_gram14_right_eq box26397_12_gram15_checked box26397_12_gram16_checked

private def box26397_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram13_right.bind (run row26397Orientation.signs 6 0x964090429274706276426042))).map Grid.toRows)
private def box26397_12_gram19_run0 : Option (Grid 12) := box26397_12_gram19_run0Rows.map Grid.ofRows
private theorem box26397_12_gram19_run0_eq : (box26397_12_gram13_right.bind (run row26397Orientation.signs 6 0x964090429274706276426042)) = box26397_12_gram19_run0 := by decide +kernel

private theorem box26397_12_gram19_run : box26397_12_gram13_right.bind (run row26397Orientation.signs 6 0x964090429274706276426042) = box26397_12_gram19_run0 :=
  box26397_12_gram19_run0_eq

private def box26397_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram19_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box26397_12_gram19_left : Option (Grid 12) := box26397_12_gram19_leftRows.map Grid.ofRows
private theorem box26397_12_gram19_left_eq : splitChild? row26397Orientation.signs box26397_12_gram19_run0 0 0 4 7 (-140339654262072) false = box26397_12_gram19_left := by decide +kernel

private def box26397_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_12_gram19_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box26397_12_gram19_right : Option (Grid 12) := box26397_12_gram19_rightRows.map Grid.ofRows
private theorem box26397_12_gram19_right_eq : splitChild? row26397Orientation.signs box26397_12_gram19_run0 0 0 4 7 (-140339654262072) true = box26397_12_gram19_right := by decide +kernel

private def box26397_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram19_left.bind (run row26397Orientation.signs 11 0x70949074906270427094609496749274907270627642))).map Grid.toRows)
private def box26397_12_gram20_run0 : Option (Grid 12) := box26397_12_gram20_run0Rows.map Grid.ofRows
private theorem box26397_12_gram20_run0_eq : (box26397_12_gram19_left.bind (run row26397Orientation.signs 11 0x70949074906270427094609496749274907270627642)) = box26397_12_gram20_run0 := by decide +kernel

private theorem box26397_12_gram20_run : box26397_12_gram19_left.bind (run row26397Orientation.signs 11 0x70949074906270427094609496749274907270627642) = box26397_12_gram20_run0 :=
  box26397_12_gram20_run0_eq

def box26397_12_gram20 : Tree 12 := .close 11 0x70949074906270427094609496749274907270627642
private theorem box26397_12_gram20_checked : box26397_12_gram20.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box26397_12_gram20_run (by decide +kernel)

private def box26397_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_12_gram19_right.bind (run row26397Orientation.signs 8 0x70424270742070949062904296749274))).map Grid.toRows)
private def box26397_12_gram21_run0 : Option (Grid 12) := box26397_12_gram21_run0Rows.map Grid.ofRows
private theorem box26397_12_gram21_run0_eq : (box26397_12_gram19_right.bind (run row26397Orientation.signs 8 0x70424270742070949062904296749274)) = box26397_12_gram21_run0 := by decide +kernel

private theorem box26397_12_gram21_run : box26397_12_gram19_right.bind (run row26397Orientation.signs 8 0x70424270742070949062904296749274) = box26397_12_gram21_run0 :=
  box26397_12_gram21_run0_eq

def box26397_12_gram21 : Tree 12 := .close 8 0x70424270742070949062904296749274
private theorem box26397_12_gram21_checked : box26397_12_gram21.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box26397_12_gram21_run (by decide +kernel)

def box26397_12_gram19 : Tree 12 := .split 6 0x964090429274706276426042 4 7 (-140339654262072) box26397_12_gram20 box26397_12_gram21
private theorem box26397_12_gram19_checked : box26397_12_gram19.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram19_run box26397_12_gram19_left_eq box26397_12_gram19_right_eq box26397_12_gram20_checked box26397_12_gram21_checked

def box26397_12_gram13 : Tree 12 := .split 0 0x0 2 4 (-66259257042573) box26397_12_gram14 box26397_12_gram19
private theorem box26397_12_gram13_checked : box26397_12_gram13.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram13_run box26397_12_gram13_left_eq box26397_12_gram13_right_eq box26397_12_gram14_checked box26397_12_gram19_checked

def box26397_12_gram11 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box26397_12_gram12 box26397_12_gram13
private theorem box26397_12_gram11_checked : box26397_12_gram11.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box26397_12_gram11_run box26397_12_gram11_left_eq box26397_12_gram11_right_eq box26397_12_gram12_checked box26397_12_gram13_checked

def box26397_12_gram1 : Tree 12 := .split 1 0xa784 2 4 (-105930352600688) box26397_12_gram2 box26397_12_gram11
theorem box26397_12_gram1_checked : box26397_12_gram1.checkToFrom row26397Orientation.signs (fun _ => false) box26397_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box26397_12_gram1_run box26397_12_gram1_left_eq box26397_12_gram1_right_eq box26397_12_gram2_checked box26397_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
