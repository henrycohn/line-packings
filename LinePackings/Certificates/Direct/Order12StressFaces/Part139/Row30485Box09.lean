module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30485_9_start : Option (Grid 12) := box30485_9_startRows.map Grid.ofRows
private theorem box30485_9_start_eq : (some (angleStart row30485Pattern row30485Cuts (207112806300908, 207482242207841))) = box30485_9_start := by decide +kernel

private def box30485_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_start.bind (run row30485Orientation.signs 2 0x54976082))).map Grid.toRows)
private def box30485_9_gram0_run0 : Option (Grid 12) := box30485_9_gram0_run0Rows.map Grid.ofRows
private theorem box30485_9_gram0_run0_eq : (box30485_9_start.bind (run row30485Orientation.signs 2 0x54976082)) = box30485_9_gram0_run0 := by decide +kernel

private theorem box30485_9_gram0_run : box30485_9_start.bind (run row30485Orientation.signs 2 0x54976082) = box30485_9_gram0_run0 :=
  box30485_9_gram0_run0_eq

private def box30485_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram0_run0 0 0 5 6 (114266529937850) false).map Grid.toRows)
private def box30485_9_gram0_left : Option (Grid 12) := box30485_9_gram0_leftRows.map Grid.ofRows
private theorem box30485_9_gram0_left_eq : splitChild? row30485Orientation.signs box30485_9_gram0_run0 0 0 5 6 (114266529937850) false = box30485_9_gram0_left := by decide +kernel

private def box30485_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram0_run0 0 0 5 6 (114266529937850) true).map Grid.toRows)
private def box30485_9_gram0_right : Option (Grid 12) := box30485_9_gram0_rightRows.map Grid.ofRows
private theorem box30485_9_gram0_right_eq : splitChild? row30485Orientation.signs box30485_9_gram0_run0 0 0 5 6 (114266529937850) true = box30485_9_gram0_right := by decide +kernel

private def box30485_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062))).map Grid.toRows)
private def box30485_9_gram1_run0 : Option (Grid 12) := box30485_9_gram1_run0Rows.map Grid.ofRows
private theorem box30485_9_gram1_run0_eq : (box30485_9_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062)) = box30485_9_gram1_run0 := by decide +kernel

private theorem box30485_9_gram1_run : box30485_9_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062) = box30485_9_gram1_run0 :=
  box30485_9_gram1_run0_eq

private def box30485_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram1_run0 0 0 4 5 (98648326336693) false).map Grid.toRows)
private def box30485_9_gram1_left : Option (Grid 12) := box30485_9_gram1_leftRows.map Grid.ofRows
private theorem box30485_9_gram1_left_eq : splitChild? row30485Orientation.signs box30485_9_gram1_run0 0 0 4 5 (98648326336693) false = box30485_9_gram1_left := by decide +kernel

private def box30485_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram1_run0 0 0 4 5 (98648326336693) true).map Grid.toRows)
private def box30485_9_gram1_right : Option (Grid 12) := box30485_9_gram1_rightRows.map Grid.ofRows
private theorem box30485_9_gram1_right_eq : splitChild? row30485Orientation.signs box30485_9_gram1_run0 0 0 4 5 (98648326336693) true = box30485_9_gram1_right := by decide +kernel

private theorem box30485_9_gram2_run : box30485_9_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_9_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_9_gram1_left

private def box30485_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram1_left 0 0 5 6 (70920712944973) false).map Grid.toRows)
private def box30485_9_gram2_left : Option (Grid 12) := box30485_9_gram2_leftRows.map Grid.ofRows
private theorem box30485_9_gram2_left_eq : splitChild? row30485Orientation.signs box30485_9_gram1_left 0 0 5 6 (70920712944973) false = box30485_9_gram2_left := by decide +kernel

private def box30485_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram1_left 0 0 5 6 (70920712944973) true).map Grid.toRows)
private def box30485_9_gram2_right : Option (Grid 12) := box30485_9_gram2_rightRows.map Grid.ofRows
private theorem box30485_9_gram2_right_eq : splitChild? row30485Orientation.signs box30485_9_gram1_left 0 0 5 6 (70920712944973) true = box30485_9_gram2_right := by decide +kernel

private def box30485_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram2_left.bind (run row30485Orientation.signs 22 0xb754b762547175617120b49774a6b475b2657165b76271502150762075206520b26570655062765260525061))).map Grid.toRows)
private def box30485_9_gram3_run0 : Option (Grid 12) := box30485_9_gram3_run0Rows.map Grid.ofRows
private theorem box30485_9_gram3_run0_eq : (box30485_9_gram2_left.bind (run row30485Orientation.signs 22 0xb754b762547175617120b49774a6b475b2657165b76271502150762075206520b26570655062765260525061)) = box30485_9_gram3_run0 := by decide +kernel

private theorem box30485_9_gram3_run : box30485_9_gram2_left.bind (run row30485Orientation.signs 22 0xb754b762547175617120b49774a6b475b2657165b76271502150762075206520b26570655062765260525061) = box30485_9_gram3_run0 :=
  box30485_9_gram3_run0_eq

def box30485_9_gram3 : Tree 12 := .close 22 0xb754b762547175617120b49774a6b475b2657165b76271502150762075206520b26570655062765260525061
private theorem box30485_9_gram3_checked : box30485_9_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_9_gram3_run (by decide +kernel)

private def box30485_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram2_right.bind (run row30485Orientation.signs 4 0x4072706550615086))).map Grid.toRows)
private def box30485_9_gram4_run0 : Option (Grid 12) := box30485_9_gram4_run0Rows.map Grid.ofRows
private theorem box30485_9_gram4_run0_eq : (box30485_9_gram2_right.bind (run row30485Orientation.signs 4 0x4072706550615086)) = box30485_9_gram4_run0 := by decide +kernel

private theorem box30485_9_gram4_run : box30485_9_gram2_right.bind (run row30485Orientation.signs 4 0x4072706550615086) = box30485_9_gram4_run0 :=
  box30485_9_gram4_run0_eq

private def box30485_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram4_run0 0 0 4 5 (60982866599303) false).map Grid.toRows)
private def box30485_9_gram4_left : Option (Grid 12) := box30485_9_gram4_leftRows.map Grid.ofRows
private theorem box30485_9_gram4_left_eq : splitChild? row30485Orientation.signs box30485_9_gram4_run0 0 0 4 5 (60982866599303) false = box30485_9_gram4_left := by decide +kernel

private def box30485_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram4_run0 0 0 4 5 (60982866599303) true).map Grid.toRows)
private def box30485_9_gram4_right : Option (Grid 12) := box30485_9_gram4_rightRows.map Grid.ofRows
private theorem box30485_9_gram4_right_eq : splitChild? row30485Orientation.signs box30485_9_gram4_run0 0 0 4 5 (60982866599303) true = box30485_9_gram4_right := by decide +kernel

private theorem box30485_9_gram5_run : box30485_9_gram4_left.bind (run row30485Orientation.signs 0 0x0) = box30485_9_gram4_left :=
  run_from_zero row30485Orientation.signs 0 box30485_9_gram4_left

private def box30485_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram4_left 0 0 5 6 (92593621441411) false).map Grid.toRows)
private def box30485_9_gram5_left : Option (Grid 12) := box30485_9_gram5_leftRows.map Grid.ofRows
private theorem box30485_9_gram5_left_eq : splitChild? row30485Orientation.signs box30485_9_gram4_left 0 0 5 6 (92593621441411) false = box30485_9_gram5_left := by decide +kernel

private def box30485_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram4_left 0 0 5 6 (92593621441411) true).map Grid.toRows)
private def box30485_9_gram5_right : Option (Grid 12) := box30485_9_gram5_rightRows.map Grid.ofRows
private theorem box30485_9_gram5_right_eq : splitChild? row30485Orientation.signs box30485_9_gram4_left 0 0 5 6 (92593621441411) true = box30485_9_gram5_right := by decide +kernel

private def box30485_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram5_left.bind (run row30485Orientation.signs 32 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b796a7ba64a9649754965495b77165a57495747542b7a996a754b642b682b5b865b465b8607120b497b4752165b7627062b05221b6b26570657654506260525061))).map Grid.toRows)
private def box30485_9_gram6_run0 : Option (Grid 12) := box30485_9_gram6_run0Rows.map Grid.ofRows
private theorem box30485_9_gram6_run0_eq : (box30485_9_gram5_left.bind (run row30485Orientation.signs 32 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b796a7ba64a9649754965495b77165a57495747542b7a996a754b642b682b5b865b465b8607120b497b4752165b7627062b05221b6b26570657654506260525061)) = box30485_9_gram6_run0 := by decide +kernel

private def box30485_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram6_run0.bind (run row30485Orientation.signs 32 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b7))).map Grid.toRows)
private def box30485_9_gram6_run32 : Option (Grid 12) := box30485_9_gram6_run32Rows.map Grid.ofRows
private theorem box30485_9_gram6_run32_eq : (box30485_9_gram6_run0.bind (run row30485Orientation.signs 32 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b7)) = box30485_9_gram6_run32 := by decide +kernel

private def box30485_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram6_run32.bind (run row30485Orientation.signs 32 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a964975496547542))).map Grid.toRows)
private def box30485_9_gram6_run64 : Option (Grid 12) := box30485_9_gram6_run64Rows.map Grid.ofRows
private theorem box30485_9_gram6_run64_eq : (box30485_9_gram6_run32.bind (run row30485Orientation.signs 32 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a964975496547542)) = box30485_9_gram6_run64 := by decide +kernel

private def box30485_9_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram6_run64.bind (run row30485Orientation.signs 31 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964))).map Grid.toRows)
private def box30485_9_gram6_run96 : Option (Grid 12) := box30485_9_gram6_run96Rows.map Grid.ofRows
private theorem box30485_9_gram6_run96_eq : (box30485_9_gram6_run64.bind (run row30485Orientation.signs 31 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964)) = box30485_9_gram6_run96 := by decide +kernel

private theorem box30485_9_gram6_run : box30485_9_gram5_left.bind (run row30485Orientation.signs 127 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b796a7ba64a9649754965495b77165a57495747542b7a996a754b642b682b5b865b465b8607120b497b4752165b7627062b05221b6b26570657654506260525061) = box30485_9_gram6_run96 :=
  run_from_eq row30485Orientation.signs 32 95 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b796a7ba64a9649754965495b77165a57495747542b7a996a754b642b682b5b865b465b8607120b497b4752165b7627062b05221b6b26570657654506260525061 box30485_9_gram6_run0_eq (run_from_eq row30485Orientation.signs 32 63 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b7 box30485_9_gram6_run32_eq (run_from_eq row30485Orientation.signs 32 31 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a964975496547542 box30485_9_gram6_run64_eq (box30485_9_gram6_run96_eq)))

private def box30485_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram6_run96 0 0 4 5 (44323877394133) false).map Grid.toRows)
private def box30485_9_gram6_left : Option (Grid 12) := box30485_9_gram6_leftRows.map Grid.ofRows
private theorem box30485_9_gram6_left_eq : splitChild? row30485Orientation.signs box30485_9_gram6_run96 0 0 4 5 (44323877394133) false = box30485_9_gram6_left := by decide +kernel

private def box30485_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram6_run96 0 0 4 5 (44323877394133) true).map Grid.toRows)
private def box30485_9_gram6_right : Option (Grid 12) := box30485_9_gram6_rightRows.map Grid.ofRows
private theorem box30485_9_gram6_right_eq : splitChild? row30485Orientation.signs box30485_9_gram6_run96 0 0 4 5 (44323877394133) true = box30485_9_gram6_right := by decide +kernel

private def box30485_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram6_left.bind (run row30485Orientation.signs 6 0x74b5b7957495b47595747542))).map Grid.toRows)
private def box30485_9_gram7_run0 : Option (Grid 12) := box30485_9_gram7_run0Rows.map Grid.ofRows
private theorem box30485_9_gram7_run0_eq : (box30485_9_gram6_left.bind (run row30485Orientation.signs 6 0x74b5b7957495b47595747542)) = box30485_9_gram7_run0 := by decide +kernel

private theorem box30485_9_gram7_run : box30485_9_gram6_left.bind (run row30485Orientation.signs 6 0x74b5b7957495b47595747542) = box30485_9_gram7_run0 :=
  box30485_9_gram7_run0_eq

def box30485_9_gram7 : Tree 12 := .close 6 0x74b5b7957495b47595747542
private theorem box30485_9_gram7_checked : box30485_9_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box30485_9_gram7_run (by decide +kernel)

private def box30485_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram6_right.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150534031407120b7a995b796a7b49742b692b54395b475b1758465b294a57495749274ba64a964a564975496547154215484a2b762706260527542405150415360))).map Grid.toRows)
private def box30485_9_gram8_run0 : Option (Grid 12) := box30485_9_gram8_run0Rows.map Grid.ofRows
private theorem box30485_9_gram8_run0_eq : (box30485_9_gram6_right.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150534031407120b7a995b796a7b49742b692b54395b475b1758465b294a57495749274ba64a964a564975496547154215484a2b762706260527542405150415360)) = box30485_9_gram8_run0 := by decide +kernel

private def box30485_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram8_run0.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150))).map Grid.toRows)
private def box30485_9_gram8_run32 : Option (Grid 12) := box30485_9_gram8_run32Rows.map Grid.ofRows
private theorem box30485_9_gram8_run32_eq : (box30485_9_gram8_run0.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150)) = box30485_9_gram8_run32 := by decide +kernel

private def box30485_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram8_run32.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b3714371))).map Grid.toRows)
private def box30485_9_gram8_run64 : Option (Grid 12) := box30485_9_gram8_run64Rows.map Grid.ofRows
private theorem box30485_9_gram8_run64_eq : (box30485_9_gram8_run32.bind (run row30485Orientation.signs 32 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b3714371)) = box30485_9_gram8_run64 := by decide +kernel

private def box30485_9_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram8_run64.bind (run row30485Orientation.signs 8 0x816586a465a481a461a4a584a174a154))).map Grid.toRows)
private def box30485_9_gram8_run96 : Option (Grid 12) := box30485_9_gram8_run96Rows.map Grid.ofRows
private theorem box30485_9_gram8_run96_eq : (box30485_9_gram8_run64.bind (run row30485Orientation.signs 8 0x816586a465a481a461a4a584a174a154)) = box30485_9_gram8_run96 := by decide +kernel

private theorem box30485_9_gram8_run : box30485_9_gram6_right.bind (run row30485Orientation.signs 104 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150534031407120b7a995b796a7b49742b692b54395b475b1758465b294a57495749274ba64a964a564975496547154215484a2b762706260527542405150415360) = box30485_9_gram8_run96 :=
  run_from_eq row30485Orientation.signs 32 72 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150534031407120b7a995b796a7b49742b692b54395b475b1758465b294a57495749274ba64a964a564975496547154215484a2b762706260527542405150415360 box30485_9_gram8_run0_eq (run_from_eq row30485Orientation.signs 32 40 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150 box30485_9_gram8_run32_eq (run_from_eq row30485Orientation.signs 32 8 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b3714371 box30485_9_gram8_run64_eq (box30485_9_gram8_run96_eq)))

def box30485_9_gram8 : Tree 12 := .close 104 0x816586a465a481a461a4a584a174a154a5838473547387537453874387427542534274307120a3b943b953a842b6a385b475b294a574537492743274ba64a9644072b76270626052754296b1b37143717451504131407120a3b943b9b7a953a896a7b49742b692b5b475a375b17561a4b294957492749174ba64a96497549654a15471544072b7627542b37174502150534031407120b7a995b796a7b49742b692b54395b475b1758465b294a57495749274ba64a964a564975496547154215484a2b762706260527542405150415360
private theorem box30485_9_gram8_checked : box30485_9_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram8_run (by decide +kernel)

def box30485_9_gram6 : Tree 12 := .split 127 0x74bab7a995b796a7b4754375b2949274ba64a964975496544072b762754274bab7a995b796a7a29754b642b692b56395b475b2949574a2749274ba64a964975496547542536074bab7a995b796a742b692b56395b475ba64a9649754965475425360b7a995b796a754b642b674956395b4759574ba64a9649754965475425360b7a995b796a754b642b674956395b475ba64a9649754965475425360b7a995b796a763a754b642b684a57495b475a375a964a56497549654b7a976a995b796a7ba64a9649754965495b77165a57495747542b7a996a754b642b682b5b865b465b8607120b497b4752165b7627062b05221b6b26570657654506260525061 4 5 (44323877394133) box30485_9_gram7 box30485_9_gram8
private theorem box30485_9_gram6_checked : box30485_9_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box30485_9_gram6_run box30485_9_gram6_left_eq box30485_9_gram6_right_eq box30485_9_gram7_checked box30485_9_gram8_checked

private def box30485_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram5_right.bind (run row30485Orientation.signs 25 0xb294b254925495b7b49742b6b295b475b29495749274b742754295b7b49742b692b5b475b7a995b79254b762b26595747654))).map Grid.toRows)
private def box30485_9_gram9_run0 : Option (Grid 12) := box30485_9_gram9_run0Rows.map Grid.ofRows
private theorem box30485_9_gram9_run0_eq : (box30485_9_gram5_right.bind (run row30485Orientation.signs 25 0xb294b254925495b7b49742b6b295b475b29495749274b742754295b7b49742b692b5b475b7a995b79254b762b26595747654)) = box30485_9_gram9_run0 := by decide +kernel

private theorem box30485_9_gram9_run : box30485_9_gram5_right.bind (run row30485Orientation.signs 25 0xb294b254925495b7b49742b6b295b475b29495749274b742754295b7b49742b692b5b475b7a995b79254b762b26595747654) = box30485_9_gram9_run0 :=
  box30485_9_gram9_run0_eq

def box30485_9_gram9 : Tree 12 := .close 25 0xb294b254925495b7b49742b6b295b475b29495749274b742754295b7b49742b692b5b475b7a995b79254b762b26595747654
private theorem box30485_9_gram9_checked : box30485_9_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram9_run (by decide +kernel)

def box30485_9_gram5 : Tree 12 := .split 0 0x0 5 6 (92593621441411) box30485_9_gram6 box30485_9_gram9
private theorem box30485_9_gram5_checked : box30485_9_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_9_gram5_run box30485_9_gram5_left_eq box30485_9_gram5_right_eq box30485_9_gram6_checked box30485_9_gram9_checked

private def box30485_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram4_right.bind (run row30485Orientation.signs 32 0x507471547054405250425471407174517541504171204075715470545471745175415041712040757154705454717451754121607120706260525471745150412160215071204072706260527451504171204072745121602150712070626052504140727451712021602150706260525041765040727054605240515041))).map Grid.toRows)
private def box30485_9_gram10_run0 : Option (Grid 12) := box30485_9_gram10_run0Rows.map Grid.ofRows
private theorem box30485_9_gram10_run0_eq : (box30485_9_gram4_right.bind (run row30485Orientation.signs 32 0x507471547054405250425471407174517541504171204075715470545471745175415041712040757154705454717451754121607120706260525471745150412160215071204072706260527451504171204072745121602150712070626052504140727451712021602150706260525041765040727054605240515041)) = box30485_9_gram10_run0 := by decide +kernel

private def box30485_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram10_run0.bind (run row30485Orientation.signs 31 0x5074715470544052504254714071745175415041712040757154705454717451754150417120407571547054547174517541216071207062605254717451))).map Grid.toRows)
private def box30485_9_gram10_run32 : Option (Grid 12) := box30485_9_gram10_run32Rows.map Grid.ofRows
private theorem box30485_9_gram10_run32_eq : (box30485_9_gram10_run0.bind (run row30485Orientation.signs 31 0x5074715470544052504254714071745175415041712040757154705454717451754150417120407571547054547174517541216071207062605254717451)) = box30485_9_gram10_run32 := by decide +kernel

private theorem box30485_9_gram10_run : box30485_9_gram4_right.bind (run row30485Orientation.signs 63 0x507471547054405250425471407174517541504171204075715470545471745175415041712040757154705454717451754121607120706260525471745150412160215071204072706260527451504171204072745121602150712070626052504140727451712021602150706260525041765040727054605240515041) = box30485_9_gram10_run32 :=
  run_from_eq row30485Orientation.signs 32 31 0x507471547054405250425471407174517541504171204075715470545471745175415041712040757154705454717451754121607120706260525471745150412160215071204072706260527451504171204072745121602150712070626052504140727451712021602150706260525041765040727054605240515041 box30485_9_gram10_run0_eq (box30485_9_gram10_run32_eq)

private def box30485_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram10_run32 0 0 5 6 (91407999608900) false).map Grid.toRows)
private def box30485_9_gram10_left : Option (Grid 12) := box30485_9_gram10_leftRows.map Grid.ofRows
private theorem box30485_9_gram10_left_eq : splitChild? row30485Orientation.signs box30485_9_gram10_run32 0 0 5 6 (91407999608900) false = box30485_9_gram10_left := by decide +kernel

private def box30485_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram10_run32 0 0 5 6 (91407999608900) true).map Grid.toRows)
private def box30485_9_gram10_right : Option (Grid 12) := box30485_9_gram10_rightRows.map Grid.ofRows
private theorem box30485_9_gram10_right_eq : splitChild? row30485Orientation.signs box30485_9_gram10_run32 0 0 5 6 (91407999608900) true = box30485_9_gram10_right := by decide +kernel

private def box30485_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram10_left.bind (run row30485Orientation.signs 2 0x54707510))).map Grid.toRows)
private def box30485_9_gram11_run0 : Option (Grid 12) := box30485_9_gram11_run0Rows.map Grid.ofRows
private theorem box30485_9_gram11_run0_eq : (box30485_9_gram10_left.bind (run row30485Orientation.signs 2 0x54707510)) = box30485_9_gram11_run0 := by decide +kernel

private theorem box30485_9_gram11_run : box30485_9_gram10_left.bind (run row30485Orientation.signs 2 0x54707510) = box30485_9_gram11_run0 :=
  box30485_9_gram11_run0_eq

def box30485_9_gram11 : Tree 12 := .close 2 0x54707510
private theorem box30485_9_gram11_checked : box30485_9_gram11.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30485_9_gram11_run (by decide +kernel)

private def box30485_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram10_right.bind (run row30485Orientation.signs 2 0x54707510))).map Grid.toRows)
private def box30485_9_gram12_run0 : Option (Grid 12) := box30485_9_gram12_run0Rows.map Grid.ofRows
private theorem box30485_9_gram12_run0_eq : (box30485_9_gram10_right.bind (run row30485Orientation.signs 2 0x54707510)) = box30485_9_gram12_run0 := by decide +kernel

private theorem box30485_9_gram12_run : box30485_9_gram10_right.bind (run row30485Orientation.signs 2 0x54707510) = box30485_9_gram12_run0 :=
  box30485_9_gram12_run0_eq

def box30485_9_gram12 : Tree 12 := .close 2 0x54707510
private theorem box30485_9_gram12_checked : box30485_9_gram12.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram12_run (by decide +kernel)

def box30485_9_gram10 : Tree 12 := .split 63 0x507471547054405250425471407174517541504171204075715470545471745175415041712040757154705454717451754121607120706260525471745150412160215071204072706260527451504171204072745121602150712070626052504140727451712021602150706260525041765040727054605240515041 5 6 (91407999608900) box30485_9_gram11 box30485_9_gram12
private theorem box30485_9_gram10_checked : box30485_9_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30485_9_gram10_run box30485_9_gram10_left_eq box30485_9_gram10_right_eq box30485_9_gram11_checked box30485_9_gram12_checked

def box30485_9_gram4 : Tree 12 := .split 4 0x4072706550615086 4 5 (60982866599303) box30485_9_gram5 box30485_9_gram10
private theorem box30485_9_gram4_checked : box30485_9_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_9_gram4_run box30485_9_gram4_left_eq box30485_9_gram4_right_eq box30485_9_gram5_checked box30485_9_gram10_checked

def box30485_9_gram2 : Tree 12 := .split 0 0x0 5 6 (70920712944973) box30485_9_gram3 box30485_9_gram4
private theorem box30485_9_gram2_checked : box30485_9_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_9_gram2_run box30485_9_gram2_left_eq box30485_9_gram2_right_eq box30485_9_gram3_checked box30485_9_gram4_checked

private def box30485_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram1_right.bind (run row30485Orientation.signs 8 0x75405410507470544072705240515041))).map Grid.toRows)
private def box30485_9_gram13_run0 : Option (Grid 12) := box30485_9_gram13_run0Rows.map Grid.ofRows
private theorem box30485_9_gram13_run0_eq : (box30485_9_gram1_right.bind (run row30485Orientation.signs 8 0x75405410507470544072705240515041)) = box30485_9_gram13_run0 := by decide +kernel

private theorem box30485_9_gram13_run : box30485_9_gram1_right.bind (run row30485Orientation.signs 8 0x75405410507470544072705240515041) = box30485_9_gram13_run0 :=
  box30485_9_gram13_run0_eq

def box30485_9_gram13 : Tree 12 := .close 8 0x75405410507470544072705240515041
private theorem box30485_9_gram13_checked : box30485_9_gram13.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram13_run (by decide +kernel)

def box30485_9_gram1 : Tree 12 := .split 3 0x407270655062 4 5 (98648326336693) box30485_9_gram2 box30485_9_gram13
private theorem box30485_9_gram1_checked : box30485_9_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_9_gram1_run box30485_9_gram1_left_eq box30485_9_gram1_right_eq box30485_9_gram2_checked box30485_9_gram13_checked

private def box30485_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram0_right.bind (run row30485Orientation.signs 1 0x5461))).map Grid.toRows)
private def box30485_9_gram14_run0 : Option (Grid 12) := box30485_9_gram14_run0Rows.map Grid.ofRows
private theorem box30485_9_gram14_run0_eq : (box30485_9_gram0_right.bind (run row30485Orientation.signs 1 0x5461)) = box30485_9_gram14_run0 := by decide +kernel

private theorem box30485_9_gram14_run : box30485_9_gram0_right.bind (run row30485Orientation.signs 1 0x5461) = box30485_9_gram14_run0 :=
  box30485_9_gram14_run0_eq

private def box30485_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram14_run0 0 0 4 5 (78629758837625) false).map Grid.toRows)
private def box30485_9_gram14_left : Option (Grid 12) := box30485_9_gram14_leftRows.map Grid.ofRows
private theorem box30485_9_gram14_left_eq : splitChild? row30485Orientation.signs box30485_9_gram14_run0 0 0 4 5 (78629758837625) false = box30485_9_gram14_left := by decide +kernel

private def box30485_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram14_run0 0 0 4 5 (78629758837625) true).map Grid.toRows)
private def box30485_9_gram14_right : Option (Grid 12) := box30485_9_gram14_rightRows.map Grid.ofRows
private theorem box30485_9_gram14_right_eq : splitChild? row30485Orientation.signs box30485_9_gram14_run0 0 0 4 5 (78629758837625) true = box30485_9_gram14_right := by decide +kernel

private def box30485_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram14_left.bind (run row30485Orientation.signs 2 0x508665a4))).map Grid.toRows)
private def box30485_9_gram15_run0 : Option (Grid 12) := box30485_9_gram15_run0Rows.map Grid.ofRows
private theorem box30485_9_gram15_run0_eq : (box30485_9_gram14_left.bind (run row30485Orientation.signs 2 0x508665a4)) = box30485_9_gram15_run0 := by decide +kernel

private theorem box30485_9_gram15_run : box30485_9_gram14_left.bind (run row30485Orientation.signs 2 0x508665a4) = box30485_9_gram15_run0 :=
  box30485_9_gram15_run0_eq

private def box30485_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram15_run0 0 0 5 6 (142551444570459) false).map Grid.toRows)
private def box30485_9_gram15_left : Option (Grid 12) := box30485_9_gram15_leftRows.map Grid.ofRows
private theorem box30485_9_gram15_left_eq : splitChild? row30485Orientation.signs box30485_9_gram15_run0 0 0 5 6 (142551444570459) false = box30485_9_gram15_left := by decide +kernel

private def box30485_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram15_run0 0 0 5 6 (142551444570459) true).map Grid.toRows)
private def box30485_9_gram15_right : Option (Grid 12) := box30485_9_gram15_rightRows.map Grid.ofRows
private theorem box30485_9_gram15_right_eq : splitChild? row30485Orientation.signs box30485_9_gram15_run0 0 0 5 6 (142551444570459) true = box30485_9_gram15_right := by decide +kernel

private def box30485_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram15_left.bind (run row30485Orientation.signs 1 0xb265))).map Grid.toRows)
private def box30485_9_gram16_run0 : Option (Grid 12) := box30485_9_gram16_run0Rows.map Grid.ofRows
private theorem box30485_9_gram16_run0_eq : (box30485_9_gram15_left.bind (run row30485Orientation.signs 1 0xb265)) = box30485_9_gram16_run0 := by decide +kernel

private theorem box30485_9_gram16_run : box30485_9_gram15_left.bind (run row30485Orientation.signs 1 0xb265) = box30485_9_gram16_run0 :=
  box30485_9_gram16_run0_eq

private def box30485_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram16_run0 0 0 4 5 (50973582849769) false).map Grid.toRows)
private def box30485_9_gram16_left : Option (Grid 12) := box30485_9_gram16_leftRows.map Grid.ofRows
private theorem box30485_9_gram16_left_eq : splitChild? row30485Orientation.signs box30485_9_gram16_run0 0 0 4 5 (50973582849769) false = box30485_9_gram16_left := by decide +kernel

private def box30485_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_9_gram16_run0 0 0 4 5 (50973582849769) true).map Grid.toRows)
private def box30485_9_gram16_right : Option (Grid 12) := box30485_9_gram16_rightRows.map Grid.ofRows
private theorem box30485_9_gram16_right_eq : splitChild? row30485Orientation.signs box30485_9_gram16_run0 0 0 4 5 (50973582849769) true = box30485_9_gram16_right := by decide +kernel

private def box30485_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram16_left.bind (run row30485Orientation.signs 14 0x92b6b29696b592749654925495ba95b692b696b59574a56496547542))).map Grid.toRows)
private def box30485_9_gram17_run0 : Option (Grid 12) := box30485_9_gram17_run0Rows.map Grid.ofRows
private theorem box30485_9_gram17_run0_eq : (box30485_9_gram16_left.bind (run row30485Orientation.signs 14 0x92b6b29696b592749654925495ba95b692b696b59574a56496547542)) = box30485_9_gram17_run0 := by decide +kernel

private theorem box30485_9_gram17_run : box30485_9_gram16_left.bind (run row30485Orientation.signs 14 0x92b6b29696b592749654925495ba95b692b696b59574a56496547542) = box30485_9_gram17_run0 :=
  box30485_9_gram17_run0_eq

def box30485_9_gram17 : Tree 12 := .close 14 0x92b6b29696b592749654925495ba95b692b696b59574a56496547542
private theorem box30485_9_gram17_checked : box30485_9_gram17.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box30485_9_gram17_run (by decide +kernel)

private def box30485_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram16_right.bind (run row30485Orientation.signs 23 0x62b5b295b26595a465a492a4a594a57495b275927492a97295ba92baa2b9b2a9a29795b692b69274a56496549254))).map Grid.toRows)
private def box30485_9_gram18_run0 : Option (Grid 12) := box30485_9_gram18_run0Rows.map Grid.ofRows
private theorem box30485_9_gram18_run0_eq : (box30485_9_gram16_right.bind (run row30485Orientation.signs 23 0x62b5b295b26595a465a492a4a594a57495b275927492a97295ba92baa2b9b2a9a29795b692b69274a56496549254)) = box30485_9_gram18_run0 := by decide +kernel

private theorem box30485_9_gram18_run : box30485_9_gram16_right.bind (run row30485Orientation.signs 23 0x62b5b295b26595a465a492a4a594a57495b275927492a97295ba92baa2b9b2a9a29795b692b69274a56496549254) = box30485_9_gram18_run0 :=
  box30485_9_gram18_run0_eq

def box30485_9_gram18 : Tree 12 := .close 23 0x62b5b295b26595a465a492a4a594a57495b275927492a97295ba92baa2b9b2a9a29795b692b69274a56496549254
private theorem box30485_9_gram18_checked : box30485_9_gram18.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram18_run (by decide +kernel)

def box30485_9_gram16 : Tree 12 := .split 1 0xb265 4 5 (50973582849769) box30485_9_gram17 box30485_9_gram18
private theorem box30485_9_gram16_checked : box30485_9_gram16.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram15_left = true :=
  Tree.checkToFrom_split_eq box30485_9_gram16_run box30485_9_gram16_left_eq box30485_9_gram16_right_eq box30485_9_gram17_checked box30485_9_gram18_checked

private def box30485_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram15_right.bind (run row30485Orientation.signs 3 0x608560525061))).map Grid.toRows)
private def box30485_9_gram19_run0 : Option (Grid 12) := box30485_9_gram19_run0Rows.map Grid.ofRows
private theorem box30485_9_gram19_run0_eq : (box30485_9_gram15_right.bind (run row30485Orientation.signs 3 0x608560525061)) = box30485_9_gram19_run0 := by decide +kernel

private theorem box30485_9_gram19_run : box30485_9_gram15_right.bind (run row30485Orientation.signs 3 0x608560525061) = box30485_9_gram19_run0 :=
  box30485_9_gram19_run0_eq

def box30485_9_gram19 : Tree 12 := .close 3 0x608560525061
private theorem box30485_9_gram19_checked : box30485_9_gram19.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram19_run (by decide +kernel)

def box30485_9_gram15 : Tree 12 := .split 2 0x508665a4 5 6 (142551444570459) box30485_9_gram16 box30485_9_gram19
private theorem box30485_9_gram15_checked : box30485_9_gram15.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box30485_9_gram15_run box30485_9_gram15_left_eq box30485_9_gram15_right_eq box30485_9_gram16_checked box30485_9_gram19_checked

private def box30485_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_9_gram14_right.bind (run row30485Orientation.signs 14 0xa972a94292baa2b9b2a9a297429792b6b26565a49274a96496549254))).map Grid.toRows)
private def box30485_9_gram20_run0 : Option (Grid 12) := box30485_9_gram20_run0Rows.map Grid.ofRows
private theorem box30485_9_gram20_run0_eq : (box30485_9_gram14_right.bind (run row30485Orientation.signs 14 0xa972a94292baa2b9b2a9a297429792b6b26565a49274a96496549254)) = box30485_9_gram20_run0 := by decide +kernel

private theorem box30485_9_gram20_run : box30485_9_gram14_right.bind (run row30485Orientation.signs 14 0xa972a94292baa2b9b2a9a297429792b6b26565a49274a96496549254) = box30485_9_gram20_run0 :=
  box30485_9_gram20_run0_eq

def box30485_9_gram20 : Tree 12 := .close 14 0xa972a94292baa2b9b2a9a297429792b6b26565a49274a96496549254
private theorem box30485_9_gram20_checked : box30485_9_gram20.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30485_9_gram20_run (by decide +kernel)

def box30485_9_gram14 : Tree 12 := .split 1 0x5461 4 5 (78629758837625) box30485_9_gram15 box30485_9_gram20
private theorem box30485_9_gram14_checked : box30485_9_gram14.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_9_gram14_run box30485_9_gram14_left_eq box30485_9_gram14_right_eq box30485_9_gram15_checked box30485_9_gram20_checked

def box30485_9_gram0 : Tree 12 := .split 2 0x54976082 5 6 (114266529937850) box30485_9_gram1 box30485_9_gram14
private theorem box30485_9_gram0_checked : box30485_9_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_9_start = true :=
  Tree.checkToFrom_split_eq box30485_9_gram0_run box30485_9_gram0_left_eq box30485_9_gram0_right_eq box30485_9_gram1_checked box30485_9_gram14_checked

def box30485_9 : CoherenceTree 12 := .box box30485_9_gram0

theorem box30485_9_checked : box30485_9.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30485_9_gram0)
    box30485_9_start_eq box30485_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
