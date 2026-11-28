module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30378_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30378_0_start : Option (Grid 12) := box30378_0_startRows.map Grid.ofRows
private theorem box30378_0_start_eq : (some (angleStart row30378Pattern row30378Cuts (203787883138514, 204157319045446))) = box30378_0_start := by decide +kernel

private def box30378_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_start.bind (run row30378Orientation.signs 5 0x326075b9b286b3956082))).map Grid.toRows)
private def box30378_0_gram0_run0 : Option (Grid 12) := box30378_0_gram0_run0Rows.map Grid.ofRows
private theorem box30378_0_gram0_run0_eq : (box30378_0_start.bind (run row30378Orientation.signs 5 0x326075b9b286b3956082)) = box30378_0_gram0_run0 := by decide +kernel

private theorem box30378_0_gram0_run : box30378_0_start.bind (run row30378Orientation.signs 5 0x326075b9b286b3956082) = box30378_0_gram0_run0 :=
  box30378_0_gram0_run0_eq

private def box30378_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram0_run0 0 0 7 8 (114301986013549) false).map Grid.toRows)
private def box30378_0_gram0_left : Option (Grid 12) := box30378_0_gram0_leftRows.map Grid.ofRows
private theorem box30378_0_gram0_left_eq : splitChild? row30378Orientation.signs box30378_0_gram0_run0 0 0 7 8 (114301986013549) false = box30378_0_gram0_left := by decide +kernel

private def box30378_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram0_run0 0 0 7 8 (114301986013549) true).map Grid.toRows)
private def box30378_0_gram0_right : Option (Grid 12) := box30378_0_gram0_rightRows.map Grid.ofRows
private theorem box30378_0_gram0_right_eq : splitChild? row30378Orientation.signs box30378_0_gram0_run0 0 0 7 8 (114301986013549) true = box30378_0_gram0_right := by decide +kernel

private def box30378_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram0_left.bind (run row30378Orientation.signs 11 0x827682b5b2858672b2867286b2768276728072607086))).map Grid.toRows)
private def box30378_0_gram1_run0 : Option (Grid 12) := box30378_0_gram1_run0Rows.map Grid.ofRows
private theorem box30378_0_gram1_run0_eq : (box30378_0_gram0_left.bind (run row30378Orientation.signs 11 0x827682b5b2858672b2867286b2768276728072607086)) = box30378_0_gram1_run0 := by decide +kernel

private theorem box30378_0_gram1_run : box30378_0_gram0_left.bind (run row30378Orientation.signs 11 0x827682b5b2858672b2867286b2768276728072607086) = box30378_0_gram1_run0 :=
  box30378_0_gram1_run0_eq

def box30378_0_gram1 : Tree 12 := .close 11 0x827682b5b2858672b2867286b2768276728072607086
private theorem box30378_0_gram1_checked : box30378_0_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30378_0_gram1_run (by decide +kernel)

private def box30378_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram0_right.bind (run row30378Orientation.signs 2 0x98b7b786))).map Grid.toRows)
private def box30378_0_gram2_run0 : Option (Grid 12) := box30378_0_gram2_run0Rows.map Grid.ofRows
private theorem box30378_0_gram2_run0_eq : (box30378_0_gram0_right.bind (run row30378Orientation.signs 2 0x98b7b786)) = box30378_0_gram2_run0 := by decide +kernel

private theorem box30378_0_gram2_run : box30378_0_gram0_right.bind (run row30378Orientation.signs 2 0x98b7b786) = box30378_0_gram2_run0 :=
  box30378_0_gram2_run0_eq

private def box30378_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram2_run0 0 0 7 11 (75185667922939) false).map Grid.toRows)
private def box30378_0_gram2_left : Option (Grid 12) := box30378_0_gram2_leftRows.map Grid.ofRows
private theorem box30378_0_gram2_left_eq : splitChild? row30378Orientation.signs box30378_0_gram2_run0 0 0 7 11 (75185667922939) false = box30378_0_gram2_left := by decide +kernel

private def box30378_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram2_run0 0 0 7 11 (75185667922939) true).map Grid.toRows)
private def box30378_0_gram2_right : Option (Grid 12) := box30378_0_gram2_rightRows.map Grid.ofRows
private theorem box30378_0_gram2_right_eq : splitChild? row30378Orientation.signs box30378_0_gram2_run0 0 0 7 11 (75185667922939) true = box30378_0_gram2_right := by decide +kernel

private def box30378_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram2_left.bind (run row30378Orientation.signs 2 0x908696b7))).map Grid.toRows)
private def box30378_0_gram3_run0 : Option (Grid 12) := box30378_0_gram3_run0Rows.map Grid.ofRows
private theorem box30378_0_gram3_run0_eq : (box30378_0_gram2_left.bind (run row30378Orientation.signs 2 0x908696b7)) = box30378_0_gram3_run0 := by decide +kernel

private theorem box30378_0_gram3_run : box30378_0_gram2_left.bind (run row30378Orientation.signs 2 0x908696b7) = box30378_0_gram3_run0 :=
  box30378_0_gram3_run0_eq

private def box30378_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram3_run0 0 0 7 8 (159229652529497) false).map Grid.toRows)
private def box30378_0_gram3_left : Option (Grid 12) := box30378_0_gram3_leftRows.map Grid.ofRows
private theorem box30378_0_gram3_left_eq : splitChild? row30378Orientation.signs box30378_0_gram3_run0 0 0 7 8 (159229652529497) false = box30378_0_gram3_left := by decide +kernel

private def box30378_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram3_run0 0 0 7 8 (159229652529497) true).map Grid.toRows)
private def box30378_0_gram3_right : Option (Grid 12) := box30378_0_gram3_rightRows.map Grid.ofRows
private theorem box30378_0_gram3_right_eq : splitChild? row30378Orientation.signs box30378_0_gram3_run0 0 0 7 8 (159229652529497) true = box30378_0_gram3_right := by decide +kernel

private def box30378_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram3_left.bind (run row30378Orientation.signs 2 0xa3877083))).map Grid.toRows)
private def box30378_0_gram4_run0 : Option (Grid 12) := box30378_0_gram4_run0Rows.map Grid.ofRows
private theorem box30378_0_gram4_run0_eq : (box30378_0_gram3_left.bind (run row30378Orientation.signs 2 0xa3877083)) = box30378_0_gram4_run0 := by decide +kernel

private theorem box30378_0_gram4_run : box30378_0_gram3_left.bind (run row30378Orientation.signs 2 0xa3877083) = box30378_0_gram4_run0 :=
  box30378_0_gram4_run0_eq

private def box30378_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram4_run0 0 0 7 11 (44397772998424) false).map Grid.toRows)
private def box30378_0_gram4_left : Option (Grid 12) := box30378_0_gram4_leftRows.map Grid.ofRows
private theorem box30378_0_gram4_left_eq : splitChild? row30378Orientation.signs box30378_0_gram4_run0 0 0 7 11 (44397772998424) false = box30378_0_gram4_left := by decide +kernel

private def box30378_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram4_run0 0 0 7 11 (44397772998424) true).map Grid.toRows)
private def box30378_0_gram4_right : Option (Grid 12) := box30378_0_gram4_rightRows.map Grid.ofRows
private theorem box30378_0_gram4_right_eq : splitChild? row30378Orientation.signs box30378_0_gram4_run0 0 0 7 11 (44397772998424) true = box30378_0_gram4_right := by decide +kernel

private def box30378_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram4_left.bind (run row30378Orientation.signs 3 0xa6b796b775b6))).map Grid.toRows)
private def box30378_0_gram5_run0 : Option (Grid 12) := box30378_0_gram5_run0Rows.map Grid.ofRows
private theorem box30378_0_gram5_run0_eq : (box30378_0_gram4_left.bind (run row30378Orientation.signs 3 0xa6b796b775b6)) = box30378_0_gram5_run0 := by decide +kernel

private theorem box30378_0_gram5_run : box30378_0_gram4_left.bind (run row30378Orientation.signs 3 0xa6b796b775b6) = box30378_0_gram5_run0 :=
  box30378_0_gram5_run0_eq

private def box30378_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram5_run0 0 0 7 8 (136765819271523) false).map Grid.toRows)
private def box30378_0_gram5_left : Option (Grid 12) := box30378_0_gram5_leftRows.map Grid.ofRows
private theorem box30378_0_gram5_left_eq : splitChild? row30378Orientation.signs box30378_0_gram5_run0 0 0 7 8 (136765819271523) false = box30378_0_gram5_left := by decide +kernel

private def box30378_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram5_run0 0 0 7 8 (136765819271523) true).map Grid.toRows)
private def box30378_0_gram5_right : Option (Grid 12) := box30378_0_gram5_rightRows.map Grid.ofRows
private theorem box30378_0_gram5_right_eq : splitChild? row30378Orientation.signs box30378_0_gram5_run0 0 0 7 8 (136765819271523) true = box30378_0_gram5_right := by decide +kernel

private def box30378_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram5_left.bind (run row30378Orientation.signs 32 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086b276a2767295b09380937063985397537153759296809280923053b895b7a697b387928690869276b07672b59680726075b8759898b763b7b3a7a38770867083))).map Grid.toRows)
private def box30378_0_gram6_run0 : Option (Grid 12) := box30378_0_gram6_run0Rows.map Grid.ofRows
private theorem box30378_0_gram6_run0_eq : (box30378_0_gram5_left.bind (run row30378Orientation.signs 32 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086b276a2767295b09380937063985397537153759296809280923053b895b7a697b387928690869276b07672b59680726075b8759898b763b7b3a7a38770867083)) = box30378_0_gram6_run0 := by decide +kernel

private def box30378_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram6_run0.bind (run row30378Orientation.signs 32 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086))).map Grid.toRows)
private def box30378_0_gram6_run32 : Option (Grid 12) := box30378_0_gram6_run32Rows.map Grid.ofRows
private theorem box30378_0_gram6_run32_eq : (box30378_0_gram6_run0.bind (run row30378Orientation.signs 32 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086)) = box30378_0_gram6_run32 := by decide +kernel

private def box30378_0_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram6_run32.bind (run row30378Orientation.signs 32 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b1759783))).map Grid.toRows)
private def box30378_0_gram6_run64 : Option (Grid 12) := box30378_0_gram6_run64Rows.map Grid.ofRows
private theorem box30378_0_gram6_run64_eq : (box30378_0_gram6_run32.bind (run row30378Orientation.signs 32 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b1759783)) = box30378_0_gram6_run64 := by decide +kernel

private def box30378_0_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram6_run64.bind (run row30378Orientation.signs 12 0x917591a471a4a194a983a173975391537153759274b1b431))).map Grid.toRows)
private def box30378_0_gram6_run96 : Option (Grid 12) := box30378_0_gram6_run96Rows.map Grid.ofRows
private theorem box30378_0_gram6_run96_eq : (box30378_0_gram6_run64.bind (run row30378Orientation.signs 12 0x917591a471a4a194a983a173975391537153759274b1b431)) = box30378_0_gram6_run96 := by decide +kernel

private theorem box30378_0_gram6_run : box30378_0_gram5_left.bind (run row30378Orientation.signs 108 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086b276a2767295b09380937063985397537153759296809280923053b895b7a697b387928690869276b07672b59680726075b8759898b763b7b3a7a38770867083) = box30378_0_gram6_run96 :=
  run_from_eq row30378Orientation.signs 32 76 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086b276a2767295b09380937063985397537153759296809280923053b895b7a697b387928690869276b07672b59680726075b8759898b763b7b3a7a38770867083 box30378_0_gram6_run0_eq (run_from_eq row30378Orientation.signs 32 44 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086 box30378_0_gram6_run32_eq (run_from_eq row30378Orientation.signs 32 12 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b1759783 box30378_0_gram6_run64_eq (box30378_0_gram6_run96_eq)))

def box30378_0_gram6 : Tree 12 := .close 108 0x917591a471a4a194a983a173975391537153759274b1b43192803120321071ba43b9b4a974a975b853b832a8a9b798b795b7a2b792b7a1b791b721b7b3a7b497b297b387a3879086b27687b582b5729598759275b17597839753715375929280312071ba21ba32a898b795b7a2b792b7a1b7b2979086b27682b57295809398739753759271b0b2809280712021ba98b796b795b7a2b79086b276a2767295b09380937063985397537153759296809280923053b895b7a697b387928690869276b07672b59680726075b8759898b763b7b3a7a38770867083
private theorem box30378_0_gram6_checked : box30378_0_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box30378_0_gram6_run (by decide +kernel)

private def box30378_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram5_right.bind (run row30378Orientation.signs 5 0x98a79783a07398b7a387))).map Grid.toRows)
private def box30378_0_gram7_run0 : Option (Grid 12) := box30378_0_gram7_run0Rows.map Grid.ofRows
private theorem box30378_0_gram7_run0_eq : (box30378_0_gram5_right.bind (run row30378Orientation.signs 5 0x98a79783a07398b7a387)) = box30378_0_gram7_run0 := by decide +kernel

private theorem box30378_0_gram7_run : box30378_0_gram5_right.bind (run row30378Orientation.signs 5 0x98a79783a07398b7a387) = box30378_0_gram7_run0 :=
  box30378_0_gram7_run0_eq

private def box30378_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram7_run0 0 0 7 11 (29003825536167) false).map Grid.toRows)
private def box30378_0_gram7_left : Option (Grid 12) := box30378_0_gram7_leftRows.map Grid.ofRows
private theorem box30378_0_gram7_left_eq : splitChild? row30378Orientation.signs box30378_0_gram7_run0 0 0 7 11 (29003825536167) false = box30378_0_gram7_left := by decide +kernel

private def box30378_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram7_run0 0 0 7 11 (29003825536167) true).map Grid.toRows)
private def box30378_0_gram7_right : Option (Grid 12) := box30378_0_gram7_rightRows.map Grid.ofRows
private theorem box30378_0_gram7_right_eq : splitChild? row30378Orientation.signs box30378_0_gram7_run0 0 0 7 11 (29003825536167) true = box30378_0_gram7_right := by decide +kernel

private def box30378_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram7_left.bind (run row30378Orientation.signs 32 0x7531312071ba21ba3295a19491537153759271b0928021507130312021baa9b795b7a2b7b276a27672953295b093809350937063975375929280923053b895b763b7b3879286908692769680726075b8759898b7a6b796b7b3a7))).map Grid.toRows)
private def box30378_0_gram8_run0 : Option (Grid 12) := box30378_0_gram8_run0Rows.map Grid.ofRows
private theorem box30378_0_gram8_run0_eq : (box30378_0_gram7_left.bind (run row30378Orientation.signs 32 0x7531312071ba21ba3295a19491537153759271b0928021507130312021baa9b795b7a2b7b276a27672953295b093809350937063975375929280923053b895b763b7b3879286908692769680726075b8759898b7a6b796b7b3a7)) = box30378_0_gram8_run0 := by decide +kernel

private def box30378_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram8_run0.bind (run row30378Orientation.signs 13 0x7531312071ba21ba3295a19491537153759271b0928021507130))).map Grid.toRows)
private def box30378_0_gram8_run32 : Option (Grid 12) := box30378_0_gram8_run32Rows.map Grid.ofRows
private theorem box30378_0_gram8_run32_eq : (box30378_0_gram8_run0.bind (run row30378Orientation.signs 13 0x7531312071ba21ba3295a19491537153759271b0928021507130)) = box30378_0_gram8_run32 := by decide +kernel

private theorem box30378_0_gram8_run : box30378_0_gram7_left.bind (run row30378Orientation.signs 45 0x7531312071ba21ba3295a19491537153759271b0928021507130312021baa9b795b7a2b7b276a27672953295b093809350937063975375929280923053b895b763b7b3879286908692769680726075b8759898b7a6b796b7b3a7) = box30378_0_gram8_run32 :=
  run_from_eq row30378Orientation.signs 32 13 0x7531312071ba21ba3295a19491537153759271b0928021507130312021baa9b795b7a2b7b276a27672953295b093809350937063975375929280923053b895b763b7b3879286908692769680726075b8759898b7a6b796b7b3a7 box30378_0_gram8_run0_eq (box30378_0_gram8_run32_eq)

def box30378_0_gram8 : Tree 12 := .close 45 0x7531312071ba21ba3295a19491537153759271b0928021507130312021baa9b795b7a2b7b276a27672953295b093809350937063975375929280923053b895b763b7b3879286908692769680726075b8759898b7a6b796b7b3a7
private theorem box30378_0_gram8_checked : box30378_0_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box30378_0_gram8_run (by decide +kernel)

private def box30378_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram7_right.bind (run row30378Orientation.signs 32 0x6097709697837083605250b896b798a76597b09775b670a6b07680939783a0b1986065b975a898a7b09770a6a596a096a0869086b0939783a9b798b7a6b796b7b3a7))).map Grid.toRows)
private def box30378_0_gram9_run0 : Option (Grid 12) := box30378_0_gram9_run0Rows.map Grid.ofRows
private theorem box30378_0_gram9_run0_eq : (box30378_0_gram7_right.bind (run row30378Orientation.signs 32 0x6097709697837083605250b896b798a76597b09775b670a6b07680939783a0b1986065b975a898a7b09770a6a596a096a0869086b0939783a9b798b7a6b796b7b3a7)) = box30378_0_gram9_run0 := by decide +kernel

private def box30378_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram9_run0.bind (run row30378Orientation.signs 1 0x6097))).map Grid.toRows)
private def box30378_0_gram9_run32 : Option (Grid 12) := box30378_0_gram9_run32Rows.map Grid.ofRows
private theorem box30378_0_gram9_run32_eq : (box30378_0_gram9_run0.bind (run row30378Orientation.signs 1 0x6097)) = box30378_0_gram9_run32 := by decide +kernel

private theorem box30378_0_gram9_run : box30378_0_gram7_right.bind (run row30378Orientation.signs 33 0x6097709697837083605250b896b798a76597b09775b670a6b07680939783a0b1986065b975a898a7b09770a6a596a096a0869086b0939783a9b798b7a6b796b7b3a7) = box30378_0_gram9_run32 :=
  run_from_eq row30378Orientation.signs 32 1 0x6097709697837083605250b896b798a76597b09775b670a6b07680939783a0b1986065b975a898a7b09770a6a596a096a0869086b0939783a9b798b7a6b796b7b3a7 box30378_0_gram9_run0_eq (box30378_0_gram9_run32_eq)

def box30378_0_gram9 : Tree 12 := .close 33 0x6097709697837083605250b896b798a76597b09775b670a6b07680939783a0b1986065b975a898a7b09770a6a596a096a0869086b0939783a9b798b7a6b796b7b3a7
private theorem box30378_0_gram9_checked : box30378_0_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram9_run (by decide +kernel)

def box30378_0_gram7 : Tree 12 := .split 5 0x98a79783a07398b7a387 7 11 (29003825536167) box30378_0_gram8 box30378_0_gram9
private theorem box30378_0_gram7_checked : box30378_0_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box30378_0_gram7_run box30378_0_gram7_left_eq box30378_0_gram7_right_eq box30378_0_gram8_checked box30378_0_gram9_checked

def box30378_0_gram5 : Tree 12 := .split 3 0xa6b796b775b6 7 8 (136765819271523) box30378_0_gram6 box30378_0_gram7
private theorem box30378_0_gram5_checked : box30378_0_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box30378_0_gram5_run box30378_0_gram5_left_eq box30378_0_gram5_right_eq box30378_0_gram6_checked box30378_0_gram7_checked

private def box30378_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram4_right.bind (run row30378Orientation.signs 19 0x70b6b07670bab09770a6a096a0869086b076b0939783a07370629860a9b7a6b796b7b3a772b6))).map Grid.toRows)
private def box30378_0_gram10_run0 : Option (Grid 12) := box30378_0_gram10_run0Rows.map Grid.ofRows
private theorem box30378_0_gram10_run0_eq : (box30378_0_gram4_right.bind (run row30378Orientation.signs 19 0x70b6b07670bab09770a6a096a0869086b076b0939783a07370629860a9b7a6b796b7b3a772b6)) = box30378_0_gram10_run0 := by decide +kernel

private theorem box30378_0_gram10_run : box30378_0_gram4_right.bind (run row30378Orientation.signs 19 0x70b6b07670bab09770a6a096a0869086b076b0939783a07370629860a9b7a6b796b7b3a772b6) = box30378_0_gram10_run0 :=
  box30378_0_gram10_run0_eq

def box30378_0_gram10 : Tree 12 := .close 19 0x70b6b07670bab09770a6a096a0869086b076b0939783a07370629860a9b7a6b796b7b3a772b6
private theorem box30378_0_gram10_checked : box30378_0_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram10_run (by decide +kernel)

def box30378_0_gram4 : Tree 12 := .split 2 0xa3877083 7 11 (44397772998424) box30378_0_gram5 box30378_0_gram10
private theorem box30378_0_gram4_checked : box30378_0_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_0_gram4_run box30378_0_gram4_left_eq box30378_0_gram4_right_eq box30378_0_gram5_checked box30378_0_gram10_checked

private def box30378_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram3_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_0_gram11_run0 : Option (Grid 12) := box30378_0_gram11_run0Rows.map Grid.ofRows
private theorem box30378_0_gram11_run0_eq : (box30378_0_gram3_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_0_gram11_run0 := by decide +kernel

private theorem box30378_0_gram11_run : box30378_0_gram3_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_0_gram11_run0 :=
  box30378_0_gram11_run0_eq

private def box30378_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram11_run0 0 0 7 11 (44397772998424) false).map Grid.toRows)
private def box30378_0_gram11_left : Option (Grid 12) := box30378_0_gram11_leftRows.map Grid.ofRows
private theorem box30378_0_gram11_left_eq : splitChild? row30378Orientation.signs box30378_0_gram11_run0 0 0 7 11 (44397772998424) false = box30378_0_gram11_left := by decide +kernel

private def box30378_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram11_run0 0 0 7 11 (44397772998424) true).map Grid.toRows)
private def box30378_0_gram11_right : Option (Grid 12) := box30378_0_gram11_rightRows.map Grid.ofRows
private theorem box30378_0_gram11_right_eq : splitChild? row30378Orientation.signs box30378_0_gram11_run0 0 0 7 11 (44397772998424) true = box30378_0_gram11_right := by decide +kernel

private def box30378_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram11_left.bind (run row30378Orientation.signs 1 0xa9b7))).map Grid.toRows)
private def box30378_0_gram12_run0 : Option (Grid 12) := box30378_0_gram12_run0Rows.map Grid.ofRows
private theorem box30378_0_gram12_run0_eq : (box30378_0_gram11_left.bind (run row30378Orientation.signs 1 0xa9b7)) = box30378_0_gram12_run0 := by decide +kernel

private theorem box30378_0_gram12_run : box30378_0_gram11_left.bind (run row30378Orientation.signs 1 0xa9b7) = box30378_0_gram12_run0 :=
  box30378_0_gram12_run0_eq

private def box30378_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram12_run0 0 0 7 8 (181693485787471) false).map Grid.toRows)
private def box30378_0_gram12_left : Option (Grid 12) := box30378_0_gram12_leftRows.map Grid.ofRows
private theorem box30378_0_gram12_left_eq : splitChild? row30378Orientation.signs box30378_0_gram12_run0 0 0 7 8 (181693485787471) false = box30378_0_gram12_left := by decide +kernel

private def box30378_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram12_run0 0 0 7 8 (181693485787471) true).map Grid.toRows)
private def box30378_0_gram12_right : Option (Grid 12) := box30378_0_gram12_rightRows.map Grid.ofRows
private theorem box30378_0_gram12_right_eq : splitChild? row30378Orientation.signs box30378_0_gram12_run0 0 0 7 8 (181693485787471) true = box30378_0_gram12_right := by decide +kernel

private def box30378_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram12_left.bind (run row30378Orientation.signs 13 0x75a8a5b775a8a59775a8a5979086a08375b8b3a896b7a3879783))).map Grid.toRows)
private def box30378_0_gram13_run0 : Option (Grid 12) := box30378_0_gram13_run0Rows.map Grid.ofRows
private theorem box30378_0_gram13_run0_eq : (box30378_0_gram12_left.bind (run row30378Orientation.signs 13 0x75a8a5b775a8a59775a8a5979086a08375b8b3a896b7a3879783)) = box30378_0_gram13_run0 := by decide +kernel

private theorem box30378_0_gram13_run : box30378_0_gram12_left.bind (run row30378Orientation.signs 13 0x75a8a5b775a8a59775a8a5979086a08375b8b3a896b7a3879783) = box30378_0_gram13_run0 :=
  box30378_0_gram13_run0_eq

private def box30378_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram13_run0 0 0 7 11 (29003825536167) false).map Grid.toRows)
private def box30378_0_gram13_left : Option (Grid 12) := box30378_0_gram13_leftRows.map Grid.ofRows
private theorem box30378_0_gram13_left_eq : splitChild? row30378Orientation.signs box30378_0_gram13_run0 0 0 7 11 (29003825536167) false = box30378_0_gram13_left := by decide +kernel

private def box30378_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram13_run0 0 0 7 11 (29003825536167) true).map Grid.toRows)
private def box30378_0_gram13_right : Option (Grid 12) := box30378_0_gram13_rightRows.map Grid.ofRows
private theorem box30378_0_gram13_right_eq : splitChild? row30378Orientation.signs box30378_0_gram13_run0 0 0 7 11 (29003825536167) true = box30378_0_gram13_right := by decide +kernel

private def box30378_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram13_left.bind (run row30378Orientation.signs 18 0xa9b796b795b7978398b595b79783312098b521533260a5b795b763a775a8a6b7a5b763b7))).map Grid.toRows)
private def box30378_0_gram14_run0 : Option (Grid 12) := box30378_0_gram14_run0Rows.map Grid.ofRows
private theorem box30378_0_gram14_run0_eq : (box30378_0_gram13_left.bind (run row30378Orientation.signs 18 0xa9b796b795b7978398b595b79783312098b521533260a5b795b763a775a8a6b7a5b763b7)) = box30378_0_gram14_run0 := by decide +kernel

private theorem box30378_0_gram14_run : box30378_0_gram13_left.bind (run row30378Orientation.signs 18 0xa9b796b795b7978398b595b79783312098b521533260a5b795b763a775a8a6b7a5b763b7) = box30378_0_gram14_run0 :=
  box30378_0_gram14_run0_eq

private def box30378_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram14_run0 0 0 7 8 (170461569158484) false).map Grid.toRows)
private def box30378_0_gram14_left : Option (Grid 12) := box30378_0_gram14_leftRows.map Grid.ofRows
private theorem box30378_0_gram14_left_eq : splitChild? row30378Orientation.signs box30378_0_gram14_run0 0 0 7 8 (170461569158484) false = box30378_0_gram14_left := by decide +kernel

private def box30378_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_0_gram14_run0 0 0 7 8 (170461569158484) true).map Grid.toRows)
private def box30378_0_gram14_right : Option (Grid 12) := box30378_0_gram14_rightRows.map Grid.ofRows
private theorem box30378_0_gram14_right_eq : splitChild? row30378Orientation.signs box30378_0_gram14_run0 0 0 7 8 (170461569158484) true = box30378_0_gram14_right := by decide +kernel

private def box30378_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram14_left.bind (run row30378Orientation.signs 30 0x60a3a063a0b1a051a1b771b6b076a19450936130312031baa9b7a19491b771869086b093978371533260613053b875a8a9b798a7b3a763a7a3879783))).map Grid.toRows)
private def box30378_0_gram15_run0 : Option (Grid 12) := box30378_0_gram15_run0Rows.map Grid.ofRows
private theorem box30378_0_gram15_run0_eq : (box30378_0_gram14_left.bind (run row30378Orientation.signs 30 0x60a3a063a0b1a051a1b771b6b076a19450936130312031baa9b7a19491b771869086b093978371533260613053b875a8a9b798a7b3a763a7a3879783)) = box30378_0_gram15_run0 := by decide +kernel

private theorem box30378_0_gram15_run : box30378_0_gram14_left.bind (run row30378Orientation.signs 30 0x60a3a063a0b1a051a1b771b6b076a19450936130312031baa9b7a19491b771869086b093978371533260613053b875a8a9b798a7b3a763a7a3879783) = box30378_0_gram15_run0 :=
  box30378_0_gram15_run0_eq

def box30378_0_gram15 : Tree 12 := .close 30 0x60a3a063a0b1a051a1b771b6b076a19450936130312031baa9b7a19491b771869086b093978371533260613053b875a8a9b798a7b3a763a7a3879783
private theorem box30378_0_gram15_checked : box30378_0_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box30378_0_gram15_run (by decide +kernel)

private def box30378_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram14_right.bind (run row30378Orientation.signs 32 0x917591a4a1949753a1b071b071baa9b795b7a1b791b771867086b076a094b093809370939873a0639753715360824051613031ba75b853b875a8b3a898b786b763a7b387a387908698b55093))).map Grid.toRows)
private def box30378_0_gram16_run0 : Option (Grid 12) := box30378_0_gram16_run0Rows.map Grid.ofRows
private theorem box30378_0_gram16_run0_eq : (box30378_0_gram14_right.bind (run row30378Orientation.signs 32 0x917591a4a1949753a1b071b071baa9b795b7a1b791b771867086b076a094b093809370939873a0639753715360824051613031ba75b853b875a8b3a898b786b763a7b387a387908698b55093)) = box30378_0_gram16_run0 := by decide +kernel

private def box30378_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram16_run0.bind (run row30378Orientation.signs 6 0x917591a4a1949753a1b071b0))).map Grid.toRows)
private def box30378_0_gram16_run32 : Option (Grid 12) := box30378_0_gram16_run32Rows.map Grid.ofRows
private theorem box30378_0_gram16_run32_eq : (box30378_0_gram16_run0.bind (run row30378Orientation.signs 6 0x917591a4a1949753a1b071b0)) = box30378_0_gram16_run32 := by decide +kernel

private theorem box30378_0_gram16_run : box30378_0_gram14_right.bind (run row30378Orientation.signs 38 0x917591a4a1949753a1b071b071baa9b795b7a1b791b771867086b076a094b093809370939873a0639753715360824051613031ba75b853b875a8b3a898b786b763a7b387a387908698b55093) = box30378_0_gram16_run32 :=
  run_from_eq row30378Orientation.signs 32 6 0x917591a4a1949753a1b071b071baa9b795b7a1b791b771867086b076a094b093809370939873a0639753715360824051613031ba75b853b875a8b3a898b786b763a7b387a387908698b55093 box30378_0_gram16_run0_eq (box30378_0_gram16_run32_eq)

def box30378_0_gram16 : Tree 12 := .close 38 0x917591a4a1949753a1b071b071baa9b795b7a1b791b771867086b076a094b093809370939873a0639753715360824051613031ba75b853b875a8b3a898b786b763a7b387a387908698b55093
private theorem box30378_0_gram16_checked : box30378_0_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram16_run (by decide +kernel)

def box30378_0_gram14 : Tree 12 := .split 18 0xa9b796b795b7978398b595b79783312098b521533260a5b795b763a775a8a6b7a5b763b7 7 8 (170461569158484) box30378_0_gram15 box30378_0_gram16
private theorem box30378_0_gram14_checked : box30378_0_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box30378_0_gram14_run box30378_0_gram14_left_eq box30378_0_gram14_right_eq box30378_0_gram15_checked box30378_0_gram16_checked

private def box30378_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram13_right.bind (run row30378Orientation.signs 32 0xa051a1b050b8b09770a6b076a185a094a0b1405181b0a5b7b09770a6a096a0869086b076b093509370639753986075b853b875a8a9b7a6b796b7a5b763b7b3a7))).map Grid.toRows)
private def box30378_0_gram17_run0 : Option (Grid 12) := box30378_0_gram17_run0Rows.map Grid.ofRows
private theorem box30378_0_gram17_run0_eq : (box30378_0_gram13_right.bind (run row30378Orientation.signs 32 0xa051a1b050b8b09770a6b076a185a094a0b1405181b0a5b7b09770a6a096a0869086b076b093509370639753986075b853b875a8a9b7a6b796b7a5b763b7b3a7)) = box30378_0_gram17_run0 := by decide +kernel

private theorem box30378_0_gram17_run : box30378_0_gram13_right.bind (run row30378Orientation.signs 32 0xa051a1b050b8b09770a6b076a185a094a0b1405181b0a5b7b09770a6a096a0869086b076b093509370639753986075b853b875a8a9b7a6b796b7a5b763b7b3a7) = box30378_0_gram17_run0 :=
  box30378_0_gram17_run0_eq

def box30378_0_gram17 : Tree 12 := .close 32 0xa051a1b050b8b09770a6b076a185a094a0b1405181b0a5b7b09770a6a096a0869086b076b093509370639753986075b853b875a8a9b7a6b796b7a5b763b7b3a7
private theorem box30378_0_gram17_checked : box30378_0_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram17_run (by decide +kernel)

def box30378_0_gram13 : Tree 12 := .split 13 0x75a8a5b775a8a59775a8a5979086a08375b8b3a896b7a3879783 7 11 (29003825536167) box30378_0_gram14 box30378_0_gram17
private theorem box30378_0_gram13_checked : box30378_0_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box30378_0_gram13_run box30378_0_gram13_left_eq box30378_0_gram13_right_eq box30378_0_gram14_checked box30378_0_gram17_checked

private def box30378_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram12_right.bind (run row30378Orientation.signs 32 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b78690867086b076b093809397839873975353b875a886b7a5b7a597b3877186318690866082613031baa9b875b8b7a8b3a898b786b763a7ba87a687b387a3876387))).map Grid.toRows)
private def box30378_0_gram18_run0 : Option (Grid 12) := box30378_0_gram18_run0Rows.map Grid.ofRows
private theorem box30378_0_gram18_run0_eq : (box30378_0_gram12_right.bind (run row30378Orientation.signs 32 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b78690867086b076b093809397839873975353b875a886b7a5b7a597b3877186318690866082613031baa9b875b8b7a8b3a898b786b763a7ba87a687b387a3876387)) = box30378_0_gram18_run0 := by decide +kernel

private def box30378_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram18_run0.bind (run row30378Orientation.signs 25 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b786))).map Grid.toRows)
private def box30378_0_gram18_run32 : Option (Grid 12) := box30378_0_gram18_run32Rows.map Grid.ofRows
private theorem box30378_0_gram18_run32_eq : (box30378_0_gram18_run0.bind (run row30378Orientation.signs 25 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b786)) = box30378_0_gram18_run32 := by decide +kernel

private theorem box30378_0_gram18_run : box30378_0_gram12_right.bind (run row30378Orientation.signs 57 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b78690867086b076b093809397839873975353b875a886b7a5b7a597b3877186318690866082613031baa9b875b8b7a8b3a898b786b763a7ba87a687b387a3876387) = box30378_0_gram18_run32 :=
  run_from_eq row30378Orientation.signs 32 25 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b78690867086b076b093809397839873975353b875a886b7a5b7a597b3877186318690866082613031baa9b875b8b7a8b3a898b786b763a7ba87a687b387a3876387 box30378_0_gram18_run0_eq (box30378_0_gram18_run32_eq)

def box30378_0_gram18 : Tree 12 := .close 57 0xb053b071507171b071bab7a8a1b7b097ba87b387b78690867086b076a185809350937153608271b096b786b7a5b7ba87b78690867086b076b093809397839873975353b875a886b7a5b7a597b3877186318690866082613031baa9b875b8b7a8b3a898b786b763a7ba87a687b387a3876387
private theorem box30378_0_gram18_checked : box30378_0_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram18_run (by decide +kernel)

def box30378_0_gram12 : Tree 12 := .split 1 0xa9b7 7 8 (181693485787471) box30378_0_gram13 box30378_0_gram18
private theorem box30378_0_gram12_checked : box30378_0_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box30378_0_gram12_run box30378_0_gram12_left_eq box30378_0_gram12_right_eq box30378_0_gram13_checked box30378_0_gram18_checked

private def box30378_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram11_right.bind (run row30378Orientation.signs 1 0xa7b8))).map Grid.toRows)
private def box30378_0_gram19_run0 : Option (Grid 12) := box30378_0_gram19_run0Rows.map Grid.ofRows
private theorem box30378_0_gram19_run0_eq : (box30378_0_gram11_right.bind (run row30378Orientation.signs 1 0xa7b8)) = box30378_0_gram19_run0 := by decide +kernel

private theorem box30378_0_gram19_run : box30378_0_gram11_right.bind (run row30378Orientation.signs 1 0xa7b8) = box30378_0_gram19_run0 :=
  box30378_0_gram19_run0_eq

def box30378_0_gram19 : Tree 12 := .close 1 0xa7b8
private theorem box30378_0_gram19_checked : box30378_0_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram19_run (by decide +kernel)

def box30378_0_gram11 : Tree 12 := .split 1 0x98b7 7 11 (44397772998424) box30378_0_gram12 box30378_0_gram19
private theorem box30378_0_gram11_checked : box30378_0_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30378_0_gram11_run box30378_0_gram11_left_eq box30378_0_gram11_right_eq box30378_0_gram12_checked box30378_0_gram19_checked

def box30378_0_gram3 : Tree 12 := .split 2 0x908696b7 7 8 (159229652529497) box30378_0_gram4 box30378_0_gram11
private theorem box30378_0_gram3_checked : box30378_0_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30378_0_gram3_run box30378_0_gram3_left_eq box30378_0_gram3_right_eq box30378_0_gram4_checked box30378_0_gram11_checked

private def box30378_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_0_gram2_right.bind (run row30378Orientation.signs 24 0xb0a990b8a9b7a0b798a7ba97a086b076b09397837083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6))).map Grid.toRows)
private def box30378_0_gram20_run0 : Option (Grid 12) := box30378_0_gram20_run0Rows.map Grid.ofRows
private theorem box30378_0_gram20_run0_eq : (box30378_0_gram2_right.bind (run row30378Orientation.signs 24 0xb0a990b8a9b7a0b798a7ba97a086b076b09397837083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6)) = box30378_0_gram20_run0 := by decide +kernel

private theorem box30378_0_gram20_run : box30378_0_gram2_right.bind (run row30378Orientation.signs 24 0xb0a990b8a9b7a0b798a7ba97a086b076b09397837083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6) = box30378_0_gram20_run0 :=
  box30378_0_gram20_run0_eq

def box30378_0_gram20 : Tree 12 := .close 24 0xb0a990b8a9b7a0b798a7ba97a086b076b09397837083a0739073706297ba87bab7a9a9b798b7a6b7a3b7b3a7ba9772b6
private theorem box30378_0_gram20_checked : box30378_0_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30378_0_gram20_run (by decide +kernel)

def box30378_0_gram2 : Tree 12 := .split 2 0x98b7b786 7 11 (75185667922939) box30378_0_gram3 box30378_0_gram20
private theorem box30378_0_gram2_checked : box30378_0_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_0_gram2_run box30378_0_gram2_left_eq box30378_0_gram2_right_eq box30378_0_gram3_checked box30378_0_gram20_checked

def box30378_0_gram0 : Tree 12 := .split 5 0x326075b9b286b3956082 7 8 (114301986013549) box30378_0_gram1 box30378_0_gram2
private theorem box30378_0_gram0_checked : box30378_0_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_0_start = true :=
  Tree.checkToFrom_split_eq box30378_0_gram0_run box30378_0_gram0_left_eq box30378_0_gram0_right_eq box30378_0_gram1_checked box30378_0_gram2_checked

def box30378_0 : CoherenceTree 12 := .box box30378_0_gram0

theorem box30378_0_checked : box30378_0.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30378_0_gram0)
    box30378_0_start_eq box30378_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
