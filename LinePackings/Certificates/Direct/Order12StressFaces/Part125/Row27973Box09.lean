module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27973Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27973 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27973_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27973Pattern row27973Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27973_9_start : Option (Grid 12) := box27973_9_startRows.map Grid.ofRows
private theorem box27973_9_start_eq : (some (angleStart row27973Pattern row27973Cuts (207482242207841, 207851678114774))) = box27973_9_start := by decide +kernel

private def box27973_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_start.bind (run row27973Orientation.signs 3 0x326452636042))).map Grid.toRows)
private def box27973_9_gram0_run0 : Option (Grid 12) := box27973_9_gram0_run0Rows.map Grid.ofRows
private theorem box27973_9_gram0_run0_eq : (box27973_9_start.bind (run row27973Orientation.signs 3 0x326452636042)) = box27973_9_gram0_run0 := by decide +kernel

private theorem box27973_9_gram0_run : box27973_9_start.bind (run row27973Orientation.signs 3 0x326452636042) = box27973_9_gram0_run0 :=
  box27973_9_gram0_run0_eq

private def box27973_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram0_run0 0 0 1 9 (115619683091268) false).map Grid.toRows)
private def box27973_9_gram0_left : Option (Grid 12) := box27973_9_gram0_leftRows.map Grid.ofRows
private theorem box27973_9_gram0_left_eq : splitChild? row27973Orientation.signs box27973_9_gram0_run0 0 0 1 9 (115619683091268) false = box27973_9_gram0_left := by decide +kernel

private def box27973_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram0_run0 0 0 1 9 (115619683091268) true).map Grid.toRows)
private def box27973_9_gram0_right : Option (Grid 12) := box27973_9_gram0_rightRows.map Grid.ofRows
private theorem box27973_9_gram0_right_eq : splitChild? row27973Orientation.signs box27973_9_gram0_run0 0 0 1 9 (115619683091268) true = box27973_9_gram0_right := by decide +kernel

private theorem box27973_9_gram1_run : box27973_9_gram0_left.bind (run row27973Orientation.signs 0 0x0) = box27973_9_gram0_left :=
  run_from_zero row27973Orientation.signs 0 box27973_9_gram0_left

private def box27973_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram0_left 0 0 5 9 (-100966386294268) false).map Grid.toRows)
private def box27973_9_gram1_left : Option (Grid 12) := box27973_9_gram1_leftRows.map Grid.ofRows
private theorem box27973_9_gram1_left_eq : splitChild? row27973Orientation.signs box27973_9_gram0_left 0 0 5 9 (-100966386294268) false = box27973_9_gram1_left := by decide +kernel

private def box27973_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram0_left 0 0 5 9 (-100966386294268) true).map Grid.toRows)
private def box27973_9_gram1_right : Option (Grid 12) := box27973_9_gram1_rightRows.map Grid.ofRows
private theorem box27973_9_gram1_right_eq : splitChild? row27973Orientation.signs box27973_9_gram0_left 0 0 5 9 (-100966386294268) true = box27973_9_gram1_right := by decide +kernel

private theorem box27973_9_gram2_run : box27973_9_gram1_left.bind (run row27973Orientation.signs 0 0x0) = box27973_9_gram1_left :=
  run_from_zero row27973Orientation.signs 0 box27973_9_gram1_left

private def box27973_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram1_left 0 0 1 9 (72108931745805) false).map Grid.toRows)
private def box27973_9_gram2_left : Option (Grid 12) := box27973_9_gram2_leftRows.map Grid.ofRows
private theorem box27973_9_gram2_left_eq : splitChild? row27973Orientation.signs box27973_9_gram1_left 0 0 1 9 (72108931745805) false = box27973_9_gram2_left := by decide +kernel

private def box27973_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram1_left 0 0 1 9 (72108931745805) true).map Grid.toRows)
private def box27973_9_gram2_right : Option (Grid 12) := box27973_9_gram2_rightRows.map Grid.ofRows
private theorem box27973_9_gram2_right_eq : splitChild? row27973Orientation.signs box27973_9_gram1_left 0 0 1 9 (72108931745805) true = box27973_9_gram2_right := by decide +kernel

private def box27973_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram2_left.bind (run row27973Orientation.signs 18 0x30b8b398b096b69560946042b0914091b081945195419831903180318193918398b18091))).map Grid.toRows)
private def box27973_9_gram3_run0 : Option (Grid 12) := box27973_9_gram3_run0Rows.map Grid.ofRows
private theorem box27973_9_gram3_run0_eq : (box27973_9_gram2_left.bind (run row27973Orientation.signs 18 0x30b8b398b096b69560946042b0914091b081945195419831903180318193918398b18091)) = box27973_9_gram3_run0 := by decide +kernel

private theorem box27973_9_gram3_run : box27973_9_gram2_left.bind (run row27973Orientation.signs 18 0x30b8b398b096b69560946042b0914091b081945195419831903180318193918398b18091) = box27973_9_gram3_run0 :=
  box27973_9_gram3_run0_eq

def box27973_9_gram3 : Tree 12 := .close 18 0x30b8b398b096b69560946042b0914091b081945195419831903180318193918398b18091
private theorem box27973_9_gram3_checked : box27973_9_gram3.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box27973_9_gram3_run (by decide +kernel)

private def box27973_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram2_right.bind (run row27973Orientation.signs 15 0x514221303210215442512130321021542130529692404091945195419031))).map Grid.toRows)
private def box27973_9_gram4_run0 : Option (Grid 12) := box27973_9_gram4_run0Rows.map Grid.ofRows
private theorem box27973_9_gram4_run0_eq : (box27973_9_gram2_right.bind (run row27973Orientation.signs 15 0x514221303210215442512130321021542130529692404091945195419031)) = box27973_9_gram4_run0 := by decide +kernel

private theorem box27973_9_gram4_run : box27973_9_gram2_right.bind (run row27973Orientation.signs 15 0x514221303210215442512130321021542130529692404091945195419031) = box27973_9_gram4_run0 :=
  box27973_9_gram4_run0_eq

def box27973_9_gram4 : Tree 12 := .close 15 0x514221303210215442512130321021542130529692404091945195419031
private theorem box27973_9_gram4_checked : box27973_9_gram4.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box27973_9_gram4_run (by decide +kernel)

def box27973_9_gram2 : Tree 12 := .split 0 0x0 1 9 (72108931745805) box27973_9_gram3 box27973_9_gram4
private theorem box27973_9_gram2_checked : box27973_9_gram2.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box27973_9_gram2_run box27973_9_gram2_left_eq box27973_9_gram2_right_eq box27973_9_gram3_checked box27973_9_gram4_checked

private def box27973_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram1_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_9_gram5_run0 : Option (Grid 12) := box27973_9_gram5_run0Rows.map Grid.ofRows
private theorem box27973_9_gram5_run0_eq : (box27973_9_gram1_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_9_gram5_run0 := by decide +kernel

private theorem box27973_9_gram5_run : box27973_9_gram1_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_9_gram5_run0 :=
  box27973_9_gram5_run0_eq

private def box27973_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram5_run0 0 0 1 9 (72108931745805) false).map Grid.toRows)
private def box27973_9_gram5_left : Option (Grid 12) := box27973_9_gram5_leftRows.map Grid.ofRows
private theorem box27973_9_gram5_left_eq : splitChild? row27973Orientation.signs box27973_9_gram5_run0 0 0 1 9 (72108931745805) false = box27973_9_gram5_left := by decide +kernel

private def box27973_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram5_run0 0 0 1 9 (72108931745805) true).map Grid.toRows)
private def box27973_9_gram5_right : Option (Grid 12) := box27973_9_gram5_rightRows.map Grid.ofRows
private theorem box27973_9_gram5_right_eq : splitChild? row27973Orientation.signs box27973_9_gram5_run0 0 0 1 9 (72108931745805) true = box27973_9_gram5_right := by decide +kernel

private def box27973_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram5_left.bind (run row27973Orientation.signs 32 0x90b8b09690836083806360424091645161906180863086b963b960b9b398b09894866183b083908360424091b38198319031803186b9b39894a78193918398b18091945198319731))).map Grid.toRows)
private def box27973_9_gram6_run0 : Option (Grid 12) := box27973_9_gram6_run0Rows.map Grid.ofRows
private theorem box27973_9_gram6_run0_eq : (box27973_9_gram5_left.bind (run row27973Orientation.signs 32 0x90b8b09690836083806360424091645161906180863086b963b960b9b398b09894866183b083908360424091b38198319031803186b9b39894a78193918398b18091945198319731)) = box27973_9_gram6_run0 := by decide +kernel

private def box27973_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram6_run0.bind (run row27973Orientation.signs 4 0x90b8b09690836083))).map Grid.toRows)
private def box27973_9_gram6_run32 : Option (Grid 12) := box27973_9_gram6_run32Rows.map Grid.ofRows
private theorem box27973_9_gram6_run32_eq : (box27973_9_gram6_run0.bind (run row27973Orientation.signs 4 0x90b8b09690836083)) = box27973_9_gram6_run32 := by decide +kernel

private theorem box27973_9_gram6_run : box27973_9_gram5_left.bind (run row27973Orientation.signs 36 0x90b8b09690836083806360424091645161906180863086b963b960b9b398b09894866183b083908360424091b38198319031803186b9b39894a78193918398b18091945198319731) = box27973_9_gram6_run32 :=
  run_from_eq row27973Orientation.signs 32 4 0x90b8b09690836083806360424091645161906180863086b963b960b9b398b09894866183b083908360424091b38198319031803186b9b39894a78193918398b18091945198319731 box27973_9_gram6_run0_eq (box27973_9_gram6_run32_eq)

def box27973_9_gram6 : Tree 12 := .close 36 0x90b8b09690836083806360424091645161906180863086b963b960b9b398b09894866183b083908360424091b38198319031803186b9b39894a78193918398b18091945198319731
private theorem box27973_9_gram6_checked : box27973_9_gram6.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box27973_9_gram6_run (by decide +kernel)

private theorem box27973_9_gram7_run : box27973_9_gram5_right.bind (run row27973Orientation.signs 0 0x0) = box27973_9_gram5_right :=
  run_from_zero row27973Orientation.signs 0 box27973_9_gram5_right

private def box27973_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram5_right 0 0 5 9 (-62686052579259) false).map Grid.toRows)
private def box27973_9_gram7_left : Option (Grid 12) := box27973_9_gram7_leftRows.map Grid.ofRows
private theorem box27973_9_gram7_left_eq : splitChild? row27973Orientation.signs box27973_9_gram5_right 0 0 5 9 (-62686052579259) false = box27973_9_gram7_left := by decide +kernel

private def box27973_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram5_right 0 0 5 9 (-62686052579259) true).map Grid.toRows)
private def box27973_9_gram7_right : Option (Grid 12) := box27973_9_gram7_rightRows.map Grid.ofRows
private theorem box27973_9_gram7_right_eq : splitChild? row27973Orientation.signs box27973_9_gram5_right 0 0 5 9 (-62686052579259) true = box27973_9_gram7_right := by decide +kernel

private theorem box27973_9_gram8_run : box27973_9_gram7_left.bind (run row27973Orientation.signs 0 0x0) = box27973_9_gram7_left :=
  run_from_zero row27973Orientation.signs 0 box27973_9_gram7_left

private def box27973_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram7_left 0 0 1 9 (93864307418536) false).map Grid.toRows)
private def box27973_9_gram8_left : Option (Grid 12) := box27973_9_gram8_leftRows.map Grid.ofRows
private theorem box27973_9_gram8_left_eq : splitChild? row27973Orientation.signs box27973_9_gram7_left 0 0 1 9 (93864307418536) false = box27973_9_gram8_left := by decide +kernel

private def box27973_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram7_left 0 0 1 9 (93864307418536) true).map Grid.toRows)
private def box27973_9_gram8_right : Option (Grid 12) := box27973_9_gram8_rightRows.map Grid.ofRows
private theorem box27973_9_gram8_right_eq : splitChild? row27973Orientation.signs box27973_9_gram7_left 0 0 1 9 (93864307418536) true = box27973_9_gram8_right := by decide +kernel

private def box27973_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram8_left.bind (run row27973Orientation.signs 10 0x608386b9529680919831924098b1409194519031))).map Grid.toRows)
private def box27973_9_gram9_run0 : Option (Grid 12) := box27973_9_gram9_run0Rows.map Grid.ofRows
private theorem box27973_9_gram9_run0_eq : (box27973_9_gram8_left.bind (run row27973Orientation.signs 10 0x608386b9529680919831924098b1409194519031)) = box27973_9_gram9_run0 := by decide +kernel

private theorem box27973_9_gram9_run : box27973_9_gram8_left.bind (run row27973Orientation.signs 10 0x608386b9529680919831924098b1409194519031) = box27973_9_gram9_run0 :=
  box27973_9_gram9_run0_eq

private def box27973_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram9_run0 0 0 5 9 (-81826219436764) false).map Grid.toRows)
private def box27973_9_gram9_left : Option (Grid 12) := box27973_9_gram9_leftRows.map Grid.ofRows
private theorem box27973_9_gram9_left_eq : splitChild? row27973Orientation.signs box27973_9_gram9_run0 0 0 5 9 (-81826219436764) false = box27973_9_gram9_left := by decide +kernel

private def box27973_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram9_run0 0 0 5 9 (-81826219436764) true).map Grid.toRows)
private def box27973_9_gram9_right : Option (Grid 12) := box27973_9_gram9_rightRows.map Grid.ofRows
private theorem box27973_9_gram9_right_eq : splitChild? row27973Orientation.signs box27973_9_gram9_run0 0 0 5 9 (-81826219436764) true = box27973_9_gram9_right := by decide +kernel

private def box27973_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram9_left.bind (run row27973Orientation.signs 32 0x40a9a0b890b8a095b0658053a07270426042504253419431403164504350425085b960b9a2965296b09650966095a07498b1b0917091509150419240a6b5b695b195b0659753506260424391509140919451))).map Grid.toRows)
private def box27973_9_gram10_run0 : Option (Grid 12) := box27973_9_gram10_run0Rows.map Grid.ofRows
private theorem box27973_9_gram10_run0_eq : (box27973_9_gram9_left.bind (run row27973Orientation.signs 32 0x40a9a0b890b8a095b0658053a07270426042504253419431403164504350425085b960b9a2965296b09650966095a07498b1b0917091509150419240a6b5b695b195b0659753506260424391509140919451)) = box27973_9_gram10_run0 := by decide +kernel

private def box27973_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram10_run0.bind (run row27973Orientation.signs 9 0x40a9a0b890b8a095b0658053a07270426042))).map Grid.toRows)
private def box27973_9_gram10_run32 : Option (Grid 12) := box27973_9_gram10_run32Rows.map Grid.ofRows
private theorem box27973_9_gram10_run32_eq : (box27973_9_gram10_run0.bind (run row27973Orientation.signs 9 0x40a9a0b890b8a095b0658053a07270426042)) = box27973_9_gram10_run32 := by decide +kernel

private theorem box27973_9_gram10_run : box27973_9_gram9_left.bind (run row27973Orientation.signs 41 0x40a9a0b890b8a095b0658053a07270426042504253419431403164504350425085b960b9a2965296b09650966095a07498b1b0917091509150419240a6b5b695b195b0659753506260424391509140919451) = box27973_9_gram10_run32 :=
  run_from_eq row27973Orientation.signs 32 9 0x40a9a0b890b8a095b0658053a07270426042504253419431403164504350425085b960b9a2965296b09650966095a07498b1b0917091509150419240a6b5b695b195b0659753506260424391509140919451 box27973_9_gram10_run0_eq (box27973_9_gram10_run32_eq)

def box27973_9_gram10 : Tree 12 := .close 41 0x40a9a0b890b8a095b0658053a07270426042504253419431403164504350425085b960b9a2965296b09650966095a07498b1b0917091509150419240a6b5b695b195b0659753506260424391509140919451
private theorem box27973_9_gram10_checked : box27973_9_gram10.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box27973_9_gram10_run (by decide +kernel)

private def box27973_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram9_right.bind (run row27973Orientation.signs 32 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a0726042809170914091983132509240524094a752966195b06597a48193b083a25398b1409132509240524063b961b994a7b695b395a395b195b36597a45391509140919451))).map Grid.toRows)
private def box27973_9_gram11_run0 : Option (Grid 12) := box27973_9_gram11_run0Rows.map Grid.ofRows
private theorem box27973_9_gram11_run0_eq : (box27973_9_gram9_right.bind (run row27973Orientation.signs 32 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a0726042809170914091983132509240524094a752966195b06597a48193b083a25398b1409132509240524063b961b994a7b695b395a395b195b36597a45391509140919451)) = box27973_9_gram11_run0 := by decide +kernel

private def box27973_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram11_run0.bind (run row27973Orientation.signs 32 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a07260428091))).map Grid.toRows)
private def box27973_9_gram11_run32 : Option (Grid 12) := box27973_9_gram11_run32Rows.map Grid.ofRows
private theorem box27973_9_gram11_run32_eq : (box27973_9_gram11_run0.bind (run row27973Orientation.signs 32 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a07260428091)) = box27973_9_gram11_run32 := by decide +kernel

private def box27973_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram11_run32.bind (run row27973Orientation.signs 26 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610))).map Grid.toRows)
private def box27973_9_gram11_run64 : Option (Grid 12) := box27973_9_gram11_run64Rows.map Grid.ofRows
private theorem box27973_9_gram11_run64_eq : (box27973_9_gram11_run32.bind (run row27973Orientation.signs 26 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610)) = box27973_9_gram11_run64 := by decide +kernel

private theorem box27973_9_gram11_run : box27973_9_gram9_right.bind (run row27973Orientation.signs 90 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a0726042809170914091983132509240524094a752966195b06597a48193b083a25398b1409132509240524063b961b994a7b695b395a395b195b36597a45391509140919451) = box27973_9_gram11_run64 :=
  run_from_eq row27973Orientation.signs 32 58 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a0726042809170914091983132509240524094a752966195b06597a48193b083a25398b1409132509240524063b961b994a7b695b395a395b195b36597a45391509140919451 box27973_9_gram11_run0_eq (run_from_eq row27973Orientation.signs 32 26 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a07260428091 box27973_9_gram11_run32_eq (box27973_9_gram11_run64_eq))

def box27973_9_gram11 : Tree 12 := .close 90 0x431043b940b9b0a894a7b397b46597a4a0948063a072604297b1b791439170914091b781a27194a0ba90b4908630213064208610321086b980b960b973b8b0a8b09697a4a1947194a09421548193a072604298b1b7917091409194a05240213060b942a75296b096b16597a4a253a0726042809170914091983132509240524094a752966195b06597a48193b083a25398b1409132509240524063b961b994a7b695b395a395b195b36597a45391509140919451
private theorem box27973_9_gram11_checked : box27973_9_gram11.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box27973_9_gram11_run (by decide +kernel)

def box27973_9_gram9 : Tree 12 := .split 10 0x608386b9529680919831924098b1409194519031 5 9 (-81826219436764) box27973_9_gram10 box27973_9_gram11
private theorem box27973_9_gram9_checked : box27973_9_gram9.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27973_9_gram9_run box27973_9_gram9_left_eq box27973_9_gram9_right_eq box27973_9_gram10_checked box27973_9_gram11_checked

private def box27973_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram8_right.bind (run row27973Orientation.signs 23 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b95296b06550419240604360424391b0915091409194519031))).map Grid.toRows)
private def box27973_9_gram12_run0 : Option (Grid 12) := box27973_9_gram12_run0Rows.map Grid.ofRows
private theorem box27973_9_gram12_run0_eq : (box27973_9_gram8_right.bind (run row27973Orientation.signs 23 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b95296b06550419240604360424391b0915091409194519031)) = box27973_9_gram12_run0 := by decide +kernel

private theorem box27973_9_gram12_run : box27973_9_gram8_right.bind (run row27973Orientation.signs 23 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b95296b06550419240604360424391b0915091409194519031) = box27973_9_gram12_run0 :=
  box27973_9_gram12_run0_eq

private def box27973_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram12_run0 0 0 5 9 (-81826219436764) false).map Grid.toRows)
private def box27973_9_gram12_left : Option (Grid 12) := box27973_9_gram12_leftRows.map Grid.ofRows
private theorem box27973_9_gram12_left_eq : splitChild? row27973Orientation.signs box27973_9_gram12_run0 0 0 5 9 (-81826219436764) false = box27973_9_gram12_left := by decide +kernel

private def box27973_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram12_run0 0 0 5 9 (-81826219436764) true).map Grid.toRows)
private def box27973_9_gram12_right : Option (Grid 12) := box27973_9_gram12_rightRows.map Grid.ofRows
private theorem box27973_9_gram12_right_eq : splitChild? row27973Orientation.signs box27973_9_gram12_run0 0 0 5 9 (-81826219436764) true = box27973_9_gram12_right := by decide +kernel

private def box27973_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram12_left.bind (run row27973Orientation.signs 6 0x312032542154529643919451))).map Grid.toRows)
private def box27973_9_gram13_run0 : Option (Grid 12) := box27973_9_gram13_run0Rows.map Grid.ofRows
private theorem box27973_9_gram13_run0_eq : (box27973_9_gram12_left.bind (run row27973Orientation.signs 6 0x312032542154529643919451)) = box27973_9_gram13_run0 := by decide +kernel

private theorem box27973_9_gram13_run : box27973_9_gram12_left.bind (run row27973Orientation.signs 6 0x312032542154529643919451) = box27973_9_gram13_run0 :=
  box27973_9_gram13_run0_eq

def box27973_9_gram13 : Tree 12 := .close 6 0x312032542154529643919451
private theorem box27973_9_gram13_checked : box27973_9_gram13.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27973_9_gram13_run (by decide +kernel)

private def box27973_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram12_right.bind (run row27973Orientation.signs 32 0x106561546054504240516190426064205296509692654062604240519260524060b9b0965096604240515096b065509160b950625296b0919240b695b0655062604240919451))).map Grid.toRows)
private def box27973_9_gram14_run0 : Option (Grid 12) := box27973_9_gram14_run0Rows.map Grid.ofRows
private theorem box27973_9_gram14_run0_eq : (box27973_9_gram12_right.bind (run row27973Orientation.signs 32 0x106561546054504240516190426064205296509692654062604240519260524060b9b0965096604240515096b065509160b950625296b0919240b695b0655062604240919451)) = box27973_9_gram14_run0 := by decide +kernel

private def box27973_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram14_run0.bind (run row27973Orientation.signs 3 0x106561546054))).map Grid.toRows)
private def box27973_9_gram14_run32 : Option (Grid 12) := box27973_9_gram14_run32Rows.map Grid.ofRows
private theorem box27973_9_gram14_run32_eq : (box27973_9_gram14_run0.bind (run row27973Orientation.signs 3 0x106561546054)) = box27973_9_gram14_run32 := by decide +kernel

private theorem box27973_9_gram14_run : box27973_9_gram12_right.bind (run row27973Orientation.signs 35 0x106561546054504240516190426064205296509692654062604240519260524060b9b0965096604240515096b065509160b950625296b0919240b695b0655062604240919451) = box27973_9_gram14_run32 :=
  run_from_eq row27973Orientation.signs 32 3 0x106561546054504240516190426064205296509692654062604240519260524060b9b0965096604240515096b065509160b950625296b0919240b695b0655062604240919451 box27973_9_gram14_run0_eq (box27973_9_gram14_run32_eq)

def box27973_9_gram14 : Tree 12 := .close 35 0x106561546054504240516190426064205296509692654062604240519260524060b9b0965096604240515096b065509160b950625296b0919240b695b0655062604240919451
private theorem box27973_9_gram14_checked : box27973_9_gram14.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27973_9_gram14_run (by decide +kernel)

def box27973_9_gram12 : Tree 12 := .split 23 0x60b9b06560b9b06560b9b06560b9b06560b9b06560b95296b06550419240604360424391b0915091409194519031 5 9 (-81826219436764) box27973_9_gram13 box27973_9_gram14
private theorem box27973_9_gram12_checked : box27973_9_gram12.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27973_9_gram12_run box27973_9_gram12_left_eq box27973_9_gram12_right_eq box27973_9_gram13_checked box27973_9_gram14_checked

def box27973_9_gram8 : Tree 12 := .split 0 0x0 1 9 (93864307418536) box27973_9_gram9 box27973_9_gram12
private theorem box27973_9_gram8_checked : box27973_9_gram8.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27973_9_gram8_run box27973_9_gram8_left_eq box27973_9_gram8_right_eq box27973_9_gram9_checked box27973_9_gram12_checked

private def box27973_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram7_right.bind (run row27973Orientation.signs 1 0xb695))).map Grid.toRows)
private def box27973_9_gram15_run0 : Option (Grid 12) := box27973_9_gram15_run0Rows.map Grid.ofRows
private theorem box27973_9_gram15_run0_eq : (box27973_9_gram7_right.bind (run row27973Orientation.signs 1 0xb695)) = box27973_9_gram15_run0 := by decide +kernel

private theorem box27973_9_gram15_run : box27973_9_gram7_right.bind (run row27973Orientation.signs 1 0xb695) = box27973_9_gram15_run0 :=
  box27973_9_gram15_run0_eq

def box27973_9_gram15 : Tree 12 := .close 1 0xb695
private theorem box27973_9_gram15_checked : box27973_9_gram15.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box27973_9_gram15_run (by decide +kernel)

def box27973_9_gram7 : Tree 12 := .split 0 0x0 5 9 (-62686052579259) box27973_9_gram8 box27973_9_gram15
private theorem box27973_9_gram7_checked : box27973_9_gram7.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box27973_9_gram7_run box27973_9_gram7_left_eq box27973_9_gram7_right_eq box27973_9_gram8_checked box27973_9_gram15_checked

def box27973_9_gram5 : Tree 12 := .split 1 0xb695 1 9 (72108931745805) box27973_9_gram6 box27973_9_gram7
private theorem box27973_9_gram5_checked : box27973_9_gram5.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box27973_9_gram5_run box27973_9_gram5_left_eq box27973_9_gram5_right_eq box27973_9_gram6_checked box27973_9_gram7_checked

def box27973_9_gram1 : Tree 12 := .split 0 0x0 5 9 (-100966386294268) box27973_9_gram2 box27973_9_gram5
private theorem box27973_9_gram1_checked : box27973_9_gram1.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27973_9_gram1_run box27973_9_gram1_left_eq box27973_9_gram1_right_eq box27973_9_gram2_checked box27973_9_gram5_checked

private theorem box27973_9_gram16_run : box27973_9_gram0_right.bind (run row27973Orientation.signs 0 0x0) = box27973_9_gram0_right :=
  run_from_zero row27973Orientation.signs 0 box27973_9_gram0_right

private def box27973_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram0_right 0 0 5 9 (-69568713813891) false).map Grid.toRows)
private def box27973_9_gram16_left : Option (Grid 12) := box27973_9_gram16_leftRows.map Grid.ofRows
private theorem box27973_9_gram16_left_eq : splitChild? row27973Orientation.signs box27973_9_gram0_right 0 0 5 9 (-69568713813891) false = box27973_9_gram16_left := by decide +kernel

private def box27973_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram0_right 0 0 5 9 (-69568713813891) true).map Grid.toRows)
private def box27973_9_gram16_right : Option (Grid 12) := box27973_9_gram16_rightRows.map Grid.ofRows
private theorem box27973_9_gram16_right_eq : splitChild? row27973Orientation.signs box27973_9_gram0_right 0 0 5 9 (-69568713813891) true = box27973_9_gram16_right := by decide +kernel

private theorem box27973_9_gram17_run : box27973_9_gram16_left.bind (run row27973Orientation.signs 0 0x0) = box27973_9_gram16_left :=
  run_from_zero row27973Orientation.signs 0 box27973_9_gram16_left

private def box27973_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram16_left 0 0 1 9 (143848025636217) false).map Grid.toRows)
private def box27973_9_gram17_left : Option (Grid 12) := box27973_9_gram17_leftRows.map Grid.ofRows
private theorem box27973_9_gram17_left_eq : splitChild? row27973Orientation.signs box27973_9_gram16_left 0 0 1 9 (143848025636217) false = box27973_9_gram17_left := by decide +kernel

private def box27973_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27973Orientation.signs box27973_9_gram16_left 0 0 1 9 (143848025636217) true).map Grid.toRows)
private def box27973_9_gram17_right : Option (Grid 12) := box27973_9_gram17_rightRows.map Grid.ofRows
private theorem box27973_9_gram17_right_eq : splitChild? row27973Orientation.signs box27973_9_gram16_left 0 0 1 9 (143848025636217) true = box27973_9_gram17_right := by decide +kernel

private def box27973_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram17_left.bind (run row27973Orientation.signs 32 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b065215442535243506243526042405121b09240324060b95296b265b0655243506243526042b291405192403240524350626042405150622130529692403240b69560434391b0915091945195419031))).map Grid.toRows)
private def box27973_9_gram18_run0 : Option (Grid 12) := box27973_9_gram18_run0Rows.map Grid.ofRows
private theorem box27973_9_gram18_run0_eq : (box27973_9_gram17_left.bind (run row27973Orientation.signs 32 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b065215442535243506243526042405121b09240324060b95296b265b0655243506243526042b291405192403240524350626042405150622130529692403240b69560434391b0915091945195419031)) = box27973_9_gram18_run0 := by decide +kernel

private def box27973_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram18_run0.bind (run row27973Orientation.signs 32 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b0652154425352435062435260424051))).map Grid.toRows)
private def box27973_9_gram18_run32 : Option (Grid 12) := box27973_9_gram18_run32Rows.map Grid.ofRows
private theorem box27973_9_gram18_run32_eq : (box27973_9_gram18_run0.bind (run row27973Orientation.signs 32 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b0652154425352435062435260424051)) = box27973_9_gram18_run32 := by decide +kernel

private def box27973_9_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram18_run32.bind (run row27973Orientation.signs 7 0x6451642121b0b190612060b9b296))).map Grid.toRows)
private def box27973_9_gram18_run64 : Option (Grid 12) := box27973_9_gram18_run64Rows.map Grid.ofRows
private theorem box27973_9_gram18_run64_eq : (box27973_9_gram18_run32.bind (run row27973Orientation.signs 7 0x6451642121b0b190612060b9b296)) = box27973_9_gram18_run64 := by decide +kernel

private theorem box27973_9_gram18_run : box27973_9_gram17_left.bind (run row27973Orientation.signs 71 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b065215442535243506243526042405121b09240324060b95296b265b0655243506243526042b291405192403240524350626042405150622130529692403240b69560434391b0915091945195419031) = box27973_9_gram18_run64 :=
  run_from_eq row27973Orientation.signs 32 39 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b065215442535243506243526042405121b09240324060b95296b265b0655243506243526042b291405192403240524350626042405150622130529692403240b69560434391b0915091945195419031 box27973_9_gram18_run0_eq (run_from_eq row27973Orientation.signs 32 7 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b0652154425352435062435260424051 box27973_9_gram18_run32_eq (box27973_9_gram18_run64_eq))

def box27973_9_gram18 : Tree 12 := .close 71 0x6451642121b0b190612060b9b296b096b69561959265b06521544253524343525342604243914251405195419431502121b09240321060b9b29652969265b065215442535243506243526042405121b09240324060b95296b265b0655243506243526042b291405192403240524350626042405150622130529692403240b69560434391b0915091945195419031
private theorem box27973_9_gram18_checked : box27973_9_gram18.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27973_9_gram18_run (by decide +kernel)

private def box27973_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram17_right.bind (run row27973Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27973_9_gram19_run0 : Option (Grid 12) := box27973_9_gram19_run0Rows.map Grid.ofRows
private theorem box27973_9_gram19_run0_eq : (box27973_9_gram17_right.bind (run row27973Orientation.signs 1 0x9051)) = box27973_9_gram19_run0 := by decide +kernel

private theorem box27973_9_gram19_run : box27973_9_gram17_right.bind (run row27973Orientation.signs 1 0x9051) = box27973_9_gram19_run0 :=
  box27973_9_gram19_run0_eq

def box27973_9_gram19 : Tree 12 := .close 1 0x9051
private theorem box27973_9_gram19_checked : box27973_9_gram19.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27973_9_gram19_run (by decide +kernel)

def box27973_9_gram17 : Tree 12 := .split 0 0x0 1 9 (143848025636217) box27973_9_gram18 box27973_9_gram19
private theorem box27973_9_gram17_checked : box27973_9_gram17.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box27973_9_gram17_run box27973_9_gram17_left_eq box27973_9_gram17_right_eq box27973_9_gram18_checked box27973_9_gram19_checked

private def box27973_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27973_9_gram16_right.bind (run row27973Orientation.signs 6 0xb596b69595b6b69595b6b695))).map Grid.toRows)
private def box27973_9_gram20_run0 : Option (Grid 12) := box27973_9_gram20_run0Rows.map Grid.ofRows
private theorem box27973_9_gram20_run0_eq : (box27973_9_gram16_right.bind (run row27973Orientation.signs 6 0xb596b69595b6b69595b6b695)) = box27973_9_gram20_run0 := by decide +kernel

private theorem box27973_9_gram20_run : box27973_9_gram16_right.bind (run row27973Orientation.signs 6 0xb596b69595b6b69595b6b695) = box27973_9_gram20_run0 :=
  box27973_9_gram20_run0_eq

def box27973_9_gram20 : Tree 12 := .close 6 0xb596b69595b6b69595b6b695
private theorem box27973_9_gram20_checked : box27973_9_gram20.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box27973_9_gram20_run (by decide +kernel)

def box27973_9_gram16 : Tree 12 := .split 0 0x0 5 9 (-69568713813891) box27973_9_gram17 box27973_9_gram20
private theorem box27973_9_gram16_checked : box27973_9_gram16.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27973_9_gram16_run box27973_9_gram16_left_eq box27973_9_gram16_right_eq box27973_9_gram17_checked box27973_9_gram20_checked

def box27973_9_gram0 : Tree 12 := .split 3 0x326452636042 1 9 (115619683091268) box27973_9_gram1 box27973_9_gram16
private theorem box27973_9_gram0_checked : box27973_9_gram0.checkToFrom row27973Orientation.signs (fun _ => false) box27973_9_start = true :=
  Tree.checkToFrom_split_eq box27973_9_gram0_run box27973_9_gram0_left_eq box27973_9_gram0_right_eq box27973_9_gram1_checked box27973_9_gram16_checked

def box27973_9 : CoherenceTree 12 := .box box27973_9_gram0

theorem box27973_9_checked : box27973_9.withAngles row27973Pattern row27973Orientation.signs row27973Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27973Pattern) (s := row27973Orientation.signs) (cuts := row27973Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27973_9_gram0)
    box27973_9_start_eq box27973_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
