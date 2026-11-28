module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box09.Bounds

/-! # Gram checks for row 29424 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram0_left.bind (run row29424Orientation.signs 5 0x60316174764060828720))).map Grid.toRows)
private def box29424_9_gram1_run0 : Option (Grid 12) := box29424_9_gram1_run0Rows.map Grid.ofRows
private theorem box29424_9_gram1_run0_eq : (box29424_9_gram0_left.bind (run row29424Orientation.signs 5 0x60316174764060828720)) = box29424_9_gram1_run0 := by decide +kernel

private theorem box29424_9_gram1_run : box29424_9_gram0_left.bind (run row29424Orientation.signs 5 0x60316174764060828720) = box29424_9_gram1_run0 :=
  box29424_9_gram1_run0_eq

private def box29424_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram1_run0 0 0 2 4 (-102458838509191) false).map Grid.toRows)
private def box29424_9_gram1_left : Option (Grid 12) := box29424_9_gram1_leftRows.map Grid.ofRows
private theorem box29424_9_gram1_left_eq : splitChild? row29424Orientation.signs box29424_9_gram1_run0 0 0 2 4 (-102458838509191) false = box29424_9_gram1_left := by decide +kernel

private def box29424_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram1_run0 0 0 2 4 (-102458838509191) true).map Grid.toRows)
private def box29424_9_gram1_right : Option (Grid 12) := box29424_9_gram1_rightRows.map Grid.ofRows
private theorem box29424_9_gram1_right_eq : splitChild? row29424Orientation.signs box29424_9_gram1_run0 0 0 2 4 (-102458838509191) true = box29424_9_gram1_right := by decide +kernel

private def box29424_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram1_left.bind (run row29424Orientation.signs 10 0x8621874081408472423181202174876484728420))).map Grid.toRows)
private def box29424_9_gram2_run0 : Option (Grid 12) := box29424_9_gram2_run0Rows.map Grid.ofRows
private theorem box29424_9_gram2_run0_eq : (box29424_9_gram1_left.bind (run row29424Orientation.signs 10 0x8621874081408472423181202174876484728420)) = box29424_9_gram2_run0 := by decide +kernel

private theorem box29424_9_gram2_run : box29424_9_gram1_left.bind (run row29424Orientation.signs 10 0x8621874081408472423181202174876484728420) = box29424_9_gram2_run0 :=
  box29424_9_gram2_run0_eq

private def box29424_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram2_run0 0 0 2 4 (-137591346855344) false).map Grid.toRows)
private def box29424_9_gram2_left : Option (Grid 12) := box29424_9_gram2_leftRows.map Grid.ofRows
private theorem box29424_9_gram2_left_eq : splitChild? row29424Orientation.signs box29424_9_gram2_run0 0 0 2 4 (-137591346855344) false = box29424_9_gram2_left := by decide +kernel

private def box29424_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram2_run0 0 0 2 4 (-137591346855344) true).map Grid.toRows)
private def box29424_9_gram2_right : Option (Grid 12) := box29424_9_gram2_rightRows.map Grid.ofRows
private theorem box29424_9_gram2_right_eq : splitChild? row29424Orientation.signs box29424_9_gram2_run0 0 0 2 4 (-137591346855344) true = box29424_9_gram2_right := by decide +kernel

private def box29424_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram2_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_9_gram3_run0 : Option (Grid 12) := box29424_9_gram3_run0Rows.map Grid.ofRows
private theorem box29424_9_gram3_run0_eq : (box29424_9_gram2_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_9_gram3_run0 := by decide +kernel

private theorem box29424_9_gram3_run : box29424_9_gram2_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_9_gram3_run0 :=
  box29424_9_gram3_run0_eq

def box29424_9_gram3 : Tree 12 := .close 1 0x4120
private theorem box29424_9_gram3_checked : box29424_9_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram3_run (by decide +kernel)

private def box29424_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram2_right.bind (run row29424Orientation.signs 32 0x5061a0517140a187a186a684608461748764a68276827082867250618621a47081407140a0876084617487647682a082708286728042862176408140a287608486728472874276428042))).map Grid.toRows)
private def box29424_9_gram4_run0 : Option (Grid 12) := box29424_9_gram4_run0Rows.map Grid.ofRows
private theorem box29424_9_gram4_run0_eq : (box29424_9_gram2_right.bind (run row29424Orientation.signs 32 0x5061a0517140a187a186a684608461748764a68276827082867250618621a47081407140a0876084617487647682a082708286728042862176408140a287608486728472874276428042)) = box29424_9_gram4_run0 := by decide +kernel

private def box29424_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram4_run0.bind (run row29424Orientation.signs 5 0x5061a0517140a187a186))).map Grid.toRows)
private def box29424_9_gram4_run32 : Option (Grid 12) := box29424_9_gram4_run32Rows.map Grid.ofRows
private theorem box29424_9_gram4_run32_eq : (box29424_9_gram4_run0.bind (run row29424Orientation.signs 5 0x5061a0517140a187a186)) = box29424_9_gram4_run32 := by decide +kernel

private theorem box29424_9_gram4_run : box29424_9_gram2_right.bind (run row29424Orientation.signs 37 0x5061a0517140a187a186a684608461748764a68276827082867250618621a47081407140a0876084617487647682a082708286728042862176408140a287608486728472874276428042) = box29424_9_gram4_run32 :=
  run_from_eq row29424Orientation.signs 32 5 0x5061a0517140a187a186a684608461748764a68276827082867250618621a47081407140a0876084617487647682a082708286728042862176408140a287608486728472874276428042 box29424_9_gram4_run0_eq (box29424_9_gram4_run32_eq)

private def box29424_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram4_run32 0 0 0 8 (104509823428640) false).map Grid.toRows)
private def box29424_9_gram4_left : Option (Grid 12) := box29424_9_gram4_leftRows.map Grid.ofRows
private theorem box29424_9_gram4_left_eq : splitChild? row29424Orientation.signs box29424_9_gram4_run32 0 0 0 8 (104509823428640) false = box29424_9_gram4_left := by decide +kernel

private def box29424_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram4_run32 0 0 0 8 (104509823428640) true).map Grid.toRows)
private def box29424_9_gram4_right : Option (Grid 12) := box29424_9_gram4_rightRows.map Grid.ofRows
private theorem box29424_9_gram4_right_eq : splitChild? row29424Orientation.signs box29424_9_gram4_run32 0 0 0 8 (104509823428640) true = box29424_9_gram4_right := by decide +kernel

private def box29424_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram4_left.bind (run row29424Orientation.signs 2 0x80748420))).map Grid.toRows)
private def box29424_9_gram5_run0 : Option (Grid 12) := box29424_9_gram5_run0Rows.map Grid.ofRows
private theorem box29424_9_gram5_run0_eq : (box29424_9_gram4_left.bind (run row29424Orientation.signs 2 0x80748420)) = box29424_9_gram5_run0 := by decide +kernel

private theorem box29424_9_gram5_run : box29424_9_gram4_left.bind (run row29424Orientation.signs 2 0x80748420) = box29424_9_gram5_run0 :=
  box29424_9_gram5_run0_eq

def box29424_9_gram5 : Tree 12 := .close 2 0x80748420
private theorem box29424_9_gram5_checked : box29424_9_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram5_run (by decide +kernel)

private def box29424_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram4_right.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764768270825471a0518621a470847081407140a187a08750a48764768270825471a0517541a3418621a470847081407140a187a087876476827082862184708140))).map Grid.toRows)
private def box29424_9_gram6_run0 : Option (Grid 12) := box29424_9_gram6_run0Rows.map Grid.ofRows
private theorem box29424_9_gram6_run0_eq : (box29424_9_gram4_right.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764768270825471a0518621a470847081407140a187a08750a48764768270825471a0517541a3418621a470847081407140a187a087876476827082862184708140)) = box29424_9_gram6_run0 := by decide +kernel

private def box29424_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram6_run0.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764))).map Grid.toRows)
private def box29424_9_gram6_run32 : Option (Grid 12) := box29424_9_gram6_run32Rows.map Grid.ofRows
private theorem box29424_9_gram6_run32_eq : (box29424_9_gram6_run0.bind (run row29424Orientation.signs 32 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764)) = box29424_9_gram6_run32 := by decide +kernel

private def box29424_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram6_run32.bind (run row29424Orientation.signs 22 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540))).map Grid.toRows)
private def box29424_9_gram6_run64 : Option (Grid 12) := box29424_9_gram6_run64Rows.map Grid.ofRows
private theorem box29424_9_gram6_run64_eq : (box29424_9_gram6_run32.bind (run row29424Orientation.signs 22 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540)) = box29424_9_gram6_run64 := by decide +kernel

private theorem box29424_9_gram6_run : box29424_9_gram4_right.bind (run row29424Orientation.signs 86 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764768270825471a0518621a470847081407140a187a08750a48764768270825471a0517541a3418621a470847081407140a187a087876476827082862184708140) = box29424_9_gram6_run64 :=
  run_from_eq row29424Orientation.signs 32 54 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764768270825471a0518621a470847081407140a187a08750a48764768270825471a0517541a3418621a470847081407140a187a087876476827082862184708140 box29424_9_gram6_run0_eq (run_from_eq row29424Orientation.signs 32 22 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764 box29424_9_gram6_run32_eq (box29424_9_gram6_run64_eq))

def box29424_9_gram6 : Tree 12 := .close 86 0x87a585a4876475a3768254818621a47085407540a3408140a48585a450a4a084a054507370825481a4708540541085a750a4a084876475a37682a371a05175418621a4708470a3707340814071405410a18750a4a08470825471a051a470847081407140a187a08750a48764768270825471a0518621a470847081407140a187a08750a48764768270825471a0517541a3418621a470847081407140a187a087876476827082862184708140
private theorem box29424_9_gram6_checked : box29424_9_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram6_run (by decide +kernel)

def box29424_9_gram4 : Tree 12 := .split 37 0x5061a0517140a187a186a684608461748764a68276827082867250618621a47081407140a0876084617487647682a082708286728042862176408140a287608486728472874276428042 0 8 (104509823428640) box29424_9_gram5 box29424_9_gram6
private theorem box29424_9_gram4_checked : box29424_9_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram4_run box29424_9_gram4_left_eq box29424_9_gram4_right_eq box29424_9_gram5_checked box29424_9_gram6_checked

def box29424_9_gram2 : Tree 12 := .split 10 0x8621874081408472423181202174876484728420 2 4 (-137591346855344) box29424_9_gram3 box29424_9_gram4
private theorem box29424_9_gram2_checked : box29424_9_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram2_run box29424_9_gram2_left_eq box29424_9_gram2_right_eq box29424_9_gram3_checked box29424_9_gram4_checked

private def box29424_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram1_right.bind (run row29424Orientation.signs 7 0x8062321021707140846270627642))).map Grid.toRows)
private def box29424_9_gram7_run0 : Option (Grid 12) := box29424_9_gram7_run0Rows.map Grid.ofRows
private theorem box29424_9_gram7_run0_eq : (box29424_9_gram1_right.bind (run row29424Orientation.signs 7 0x8062321021707140846270627642)) = box29424_9_gram7_run0 := by decide +kernel

private theorem box29424_9_gram7_run : box29424_9_gram1_right.bind (run row29424Orientation.signs 7 0x8062321021707140846270627642) = box29424_9_gram7_run0 :=
  box29424_9_gram7_run0_eq

private def box29424_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram7_run0 0 0 0 8 (84246153884063) false).map Grid.toRows)
private def box29424_9_gram7_left : Option (Grid 12) := box29424_9_gram7_leftRows.map Grid.ofRows
private theorem box29424_9_gram7_left_eq : splitChild? row29424Orientation.signs box29424_9_gram7_run0 0 0 0 8 (84246153884063) false = box29424_9_gram7_left := by decide +kernel

private def box29424_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram7_run0 0 0 0 8 (84246153884063) true).map Grid.toRows)
private def box29424_9_gram7_right : Option (Grid 12) := box29424_9_gram7_rightRows.map Grid.ofRows
private theorem box29424_9_gram7_right_eq : splitChild? row29424Orientation.signs box29424_9_gram7_run0 0 0 0 8 (84246153884063) true = box29424_9_gram7_right := by decide +kernel

private def box29424_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram7_left.bind (run row29424Orientation.signs 27 0x843083203210847283728062602187407340843042302130321070623240214042302130321021866082862132808340813084208320))).map Grid.toRows)
private def box29424_9_gram8_run0 : Option (Grid 12) := box29424_9_gram8_run0Rows.map Grid.ofRows
private theorem box29424_9_gram8_run0_eq : (box29424_9_gram7_left.bind (run row29424Orientation.signs 27 0x843083203210847283728062602187407340843042302130321070623240214042302130321021866082862132808340813084208320)) = box29424_9_gram8_run0 := by decide +kernel

private theorem box29424_9_gram8_run : box29424_9_gram7_left.bind (run row29424Orientation.signs 27 0x843083203210847283728062602187407340843042302130321070623240214042302130321021866082862132808340813084208320) = box29424_9_gram8_run0 :=
  box29424_9_gram8_run0_eq

def box29424_9_gram8 : Tree 12 := .close 27 0x843083203210847283728062602187407340843042302130321070623240214042302130321021866082862132808340813084208320
private theorem box29424_9_gram8_checked : box29424_9_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram8_run (by decide +kernel)

private theorem box29424_9_gram9_run : box29424_9_gram7_right.bind (run row29424Orientation.signs 0 0x0) = box29424_9_gram7_right :=
  run_from_zero row29424Orientation.signs 0 box29424_9_gram7_right

private def box29424_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram7_right 0 0 2 4 (-62888122685553) false).map Grid.toRows)
private def box29424_9_gram9_left : Option (Grid 12) := box29424_9_gram9_leftRows.map Grid.ofRows
private theorem box29424_9_gram9_left_eq : splitChild? row29424Orientation.signs box29424_9_gram7_right 0 0 2 4 (-62888122685553) false = box29424_9_gram9_left := by decide +kernel

private def box29424_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_9_gram7_right 0 0 2 4 (-62888122685553) true).map Grid.toRows)
private def box29424_9_gram9_right : Option (Grid 12) := box29424_9_gram9_rightRows.map Grid.ofRows
private theorem box29424_9_gram9_right_eq : splitChild? row29424Orientation.signs box29424_9_gram7_right 0 0 2 4 (-62888122685553) true = box29424_9_gram9_right := by decide +kernel

private def box29424_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram9_left.bind (run row29424Orientation.signs 32 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130832081203210a2876174928390838372706276426042873254718340734032402140423083203210706232416021847087402140217471407062764260428420))).map Grid.toRows)
private def box29424_9_gram10_run0 : Option (Grid 12) := box29424_9_gram10_run0Rows.map Grid.ofRows
private theorem box29424_9_gram10_run0_eq : (box29424_9_gram9_left.bind (run row29424Orientation.signs 32 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130832081203210a2876174928390838372706276426042873254718340734032402140423083203210706232416021847087402140217471407062764260428420)) = box29424_9_gram10_run0 := by decide +kernel

private def box29424_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram10_run0.bind (run row29424Orientation.signs 32 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130))).map Grid.toRows)
private def box29424_9_gram10_run32 : Option (Grid 12) := box29424_9_gram10_run32Rows.map Grid.ofRows
private theorem box29424_9_gram10_run32_eq : (box29424_9_gram10_run0.bind (run row29424Orientation.signs 32 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130)) = box29424_9_gram10_run32 := by decide +kernel

private def box29424_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram10_run32.bind (run row29424Orientation.signs 32 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a3709740))).map Grid.toRows)
private def box29424_9_gram10_run64 : Option (Grid 12) := box29424_9_gram10_run64Rows.map Grid.ofRows
private theorem box29424_9_gram10_run64_eq : (box29424_9_gram10_run32.bind (run row29424Orientation.signs 32 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a3709740)) = box29424_9_gram10_run64 := by decide +kernel

private def box29424_9_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram10_run64.bind (run row29424Orientation.signs 12 0xb37575b375a3b763a382a3727642a2515231632173404230))).map Grid.toRows)
private def box29424_9_gram10_run96 : Option (Grid 12) := box29424_9_gram10_run96Rows.map Grid.ofRows
private theorem box29424_9_gram10_run96_eq : (box29424_9_gram10_run64.bind (run row29424Orientation.signs 12 0xb37575b375a3b763a382a3727642a2515231632173404230)) = box29424_9_gram10_run96 := by decide +kernel

private theorem box29424_9_gram10_run : box29424_9_gram9_left.bind (run row29424Orientation.signs 108 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130832081203210a2876174928390838372706276426042873254718340734032402140423083203210706232416021847087402140217471407062764260428420) = box29424_9_gram10_run96 :=
  run_from_eq row29424Orientation.signs 32 76 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130832081203210a2876174928390838372706276426042873254718340734032402140423083203210706232416021847087402140217471407062764260428420 box29424_9_gram10_run0_eq (run_from_eq row29424Orientation.signs 32 44 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130 box29424_9_gram10_run32_eq (run_from_eq row29424Orientation.signs 32 12 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a3709740 box29424_9_gram10_run64_eq (box29424_9_gram10_run96_eq)))

def box29424_9_gram10 : Tree 12 := .close 108 0xb37575b375a3b763a382a3727642a2515231632173404230213083203210b397a287a18652a4a2846174a673b763a38286728472837270627642814271426042973287329281a4715421b321632160219780a470a370974073408140714042302130832081203210a287a087a186b165658461749043a67286728472a0727062764260428732b26152615231862194217140423081302130832081203210a2876174928390838372706276426042873254718340734032402140423083203210706232416021847087402140217471407062764260428420
private theorem box29424_9_gram10_checked : box29424_9_gram10.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box29424_9_gram10_run (by decide +kernel)

private def box29424_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_9_gram9_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_9_gram11_run0 : Option (Grid 12) := box29424_9_gram11_run0Rows.map Grid.ofRows
private theorem box29424_9_gram11_run0_eq : (box29424_9_gram9_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_9_gram11_run0 := by decide +kernel

private theorem box29424_9_gram11_run : box29424_9_gram9_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_9_gram11_run0 :=
  box29424_9_gram11_run0_eq

def box29424_9_gram11 : Tree 12 := .close 1 0x7642
private theorem box29424_9_gram11_checked : box29424_9_gram11.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box29424_9_gram11_run (by decide +kernel)

def box29424_9_gram9 : Tree 12 := .split 0 0x0 2 4 (-62888122685553) box29424_9_gram10 box29424_9_gram11
private theorem box29424_9_gram9_checked : box29424_9_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram9_run box29424_9_gram9_left_eq box29424_9_gram9_right_eq box29424_9_gram10_checked box29424_9_gram11_checked

def box29424_9_gram7 : Tree 12 := .split 7 0x8062321021707140846270627642 0 8 (84246153884063) box29424_9_gram8 box29424_9_gram9
private theorem box29424_9_gram7_checked : box29424_9_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_9_gram7_run box29424_9_gram7_left_eq box29424_9_gram7_right_eq box29424_9_gram8_checked box29424_9_gram9_checked

def box29424_9_gram1 : Tree 12 := .split 5 0x60316174764060828720 2 4 (-102458838509191) box29424_9_gram2 box29424_9_gram7
theorem box29424_9_gram1_checked : box29424_9_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_9_gram1_run box29424_9_gram1_left_eq box29424_9_gram1_right_eq box29424_9_gram2_checked box29424_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
