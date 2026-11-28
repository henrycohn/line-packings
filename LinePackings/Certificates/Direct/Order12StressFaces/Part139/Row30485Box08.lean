module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30485_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30485_8_start : Option (Grid 12) := box30485_8_startRows.map Grid.ofRows
private theorem box30485_8_start_eq : (some (angleStart row30485Pattern row30485Cuts (206743370393976, 207112806300908))) = box30485_8_start := by decide +kernel

private def box30485_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_start.bind (run row30485Orientation.signs 1 0xa274))).map Grid.toRows)
private def box30485_8_gram0_run0 : Option (Grid 12) := box30485_8_gram0_run0Rows.map Grid.ofRows
private theorem box30485_8_gram0_run0_eq : (box30485_8_start.bind (run row30485Orientation.signs 1 0xa274)) = box30485_8_gram0_run0 := by decide +kernel

private theorem box30485_8_gram0_run : box30485_8_start.bind (run row30485Orientation.signs 1 0xa274) = box30485_8_gram0_run0 :=
  box30485_8_gram0_run0_eq

private def box30485_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram0_run0 0 0 5 6 (114873703733894) false).map Grid.toRows)
private def box30485_8_gram0_left : Option (Grid 12) := box30485_8_gram0_leftRows.map Grid.ofRows
private theorem box30485_8_gram0_left_eq : splitChild? row30485Orientation.signs box30485_8_gram0_run0 0 0 5 6 (114873703733894) false = box30485_8_gram0_left := by decide +kernel

private def box30485_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram0_run0 0 0 5 6 (114873703733894) true).map Grid.toRows)
private def box30485_8_gram0_right : Option (Grid 12) := box30485_8_gram0_rightRows.map Grid.ofRows
private theorem box30485_8_gram0_right_eq : splitChild? row30485Orientation.signs box30485_8_gram0_run0 0 0 5 6 (114873703733894) true = box30485_8_gram0_right := by decide +kernel

private def box30485_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram0_left.bind (run row30485Orientation.signs 5 0x4072b265706550627652))).map Grid.toRows)
private def box30485_8_gram1_run0 : Option (Grid 12) := box30485_8_gram1_run0Rows.map Grid.ofRows
private theorem box30485_8_gram1_run0_eq : (box30485_8_gram0_left.bind (run row30485Orientation.signs 5 0x4072b265706550627652)) = box30485_8_gram1_run0 := by decide +kernel

private theorem box30485_8_gram1_run : box30485_8_gram0_left.bind (run row30485Orientation.signs 5 0x4072b265706550627652) = box30485_8_gram1_run0 :=
  box30485_8_gram1_run0_eq

private def box30485_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram1_run0 0 0 4 5 (99116330914925) false).map Grid.toRows)
private def box30485_8_gram1_left : Option (Grid 12) := box30485_8_gram1_leftRows.map Grid.ofRows
private theorem box30485_8_gram1_left_eq : splitChild? row30485Orientation.signs box30485_8_gram1_run0 0 0 4 5 (99116330914925) false = box30485_8_gram1_left := by decide +kernel

private def box30485_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram1_run0 0 0 4 5 (99116330914925) true).map Grid.toRows)
private def box30485_8_gram1_right : Option (Grid 12) := box30485_8_gram1_rightRows.map Grid.ofRows
private theorem box30485_8_gram1_right_eq : splitChild? row30485Orientation.signs box30485_8_gram1_run0 0 0 4 5 (99116330914925) true = box30485_8_gram1_right := by decide +kernel

private theorem box30485_8_gram2_run : box30485_8_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_8_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_8_gram1_left

private def box30485_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram1_left 0 0 5 6 (70713971665908) false).map Grid.toRows)
private def box30485_8_gram2_left : Option (Grid 12) := box30485_8_gram2_leftRows.map Grid.ofRows
private theorem box30485_8_gram2_left_eq : splitChild? row30485Orientation.signs box30485_8_gram1_left 0 0 5 6 (70713971665908) false = box30485_8_gram2_left := by decide +kernel

private def box30485_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram1_left 0 0 5 6 (70713971665908) true).map Grid.toRows)
private def box30485_8_gram2_right : Option (Grid 12) := box30485_8_gram2_rightRows.map Grid.ofRows
private theorem box30485_8_gram2_right_eq : splitChild? row30485Orientation.signs box30485_8_gram1_left 0 0 5 6 (70713971665908) true = box30485_8_gram2_right := by decide +kernel

private def box30485_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram2_left.bind (run row30485Orientation.signs 17 0x10a77165a164a1b071b06150a0b7b765b0657065a072b76250627652b05260525061))).map Grid.toRows)
private def box30485_8_gram3_run0 : Option (Grid 12) := box30485_8_gram3_run0Rows.map Grid.ofRows
private theorem box30485_8_gram3_run0_eq : (box30485_8_gram2_left.bind (run row30485Orientation.signs 17 0x10a77165a164a1b071b06150a0b7b765b0657065a072b76250627652b05260525061)) = box30485_8_gram3_run0 := by decide +kernel

private theorem box30485_8_gram3_run : box30485_8_gram2_left.bind (run row30485Orientation.signs 17 0x10a77165a164a1b071b06150a0b7b765b0657065a072b76250627652b05260525061) = box30485_8_gram3_run0 :=
  box30485_8_gram3_run0_eq

def box30485_8_gram3 : Tree 12 := .close 17 0x10a77165a164a1b071b06150a0b7b765b0657065a072b76250627652b05260525061
private theorem box30485_8_gram3_checked : box30485_8_gram3.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30485_8_gram3_run (by decide +kernel)

private def box30485_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram2_right.bind (run row30485Orientation.signs 4 0x4072706550615086))).map Grid.toRows)
private def box30485_8_gram4_run0 : Option (Grid 12) := box30485_8_gram4_run0Rows.map Grid.ofRows
private theorem box30485_8_gram4_run0_eq : (box30485_8_gram2_right.bind (run row30485Orientation.signs 4 0x4072706550615086)) = box30485_8_gram4_run0 := by decide +kernel

private theorem box30485_8_gram4_run : box30485_8_gram2_right.bind (run row30485Orientation.signs 4 0x4072706550615086) = box30485_8_gram4_run0 :=
  box30485_8_gram4_run0_eq

private def box30485_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram4_run0 0 0 4 5 (60673682656508) false).map Grid.toRows)
private def box30485_8_gram4_left : Option (Grid 12) := box30485_8_gram4_leftRows.map Grid.ofRows
private theorem box30485_8_gram4_left_eq : splitChild? row30485Orientation.signs box30485_8_gram4_run0 0 0 4 5 (60673682656508) false = box30485_8_gram4_left := by decide +kernel

private def box30485_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram4_run0 0 0 4 5 (60673682656508) true).map Grid.toRows)
private def box30485_8_gram4_right : Option (Grid 12) := box30485_8_gram4_rightRows.map Grid.ofRows
private theorem box30485_8_gram4_right_eq : splitChild? row30485Orientation.signs box30485_8_gram4_run0 0 0 4 5 (60673682656508) true = box30485_8_gram4_right := by decide +kernel

private def box30485_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram4_left.bind (run row30485Orientation.signs 5 0x95b6925496a795747654))).map Grid.toRows)
private def box30485_8_gram5_run0 : Option (Grid 12) := box30485_8_gram5_run0Rows.map Grid.ofRows
private theorem box30485_8_gram5_run0_eq : (box30485_8_gram4_left.bind (run row30485Orientation.signs 5 0x95b6925496a795747654)) = box30485_8_gram5_run0 := by decide +kernel

private theorem box30485_8_gram5_run : box30485_8_gram4_left.bind (run row30485Orientation.signs 5 0x95b6925496a795747654) = box30485_8_gram5_run0 :=
  box30485_8_gram5_run0_eq

private def box30485_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram5_run0 0 0 5 6 (92793837699901) false).map Grid.toRows)
private def box30485_8_gram5_left : Option (Grid 12) := box30485_8_gram5_leftRows.map Grid.ofRows
private theorem box30485_8_gram5_left_eq : splitChild? row30485Orientation.signs box30485_8_gram5_run0 0 0 5 6 (92793837699901) false = box30485_8_gram5_left := by decide +kernel

private def box30485_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram5_run0 0 0 5 6 (92793837699901) true).map Grid.toRows)
private def box30485_8_gram5_right : Option (Grid 12) := box30485_8_gram5_rightRows.map Grid.ofRows
private theorem box30485_8_gram5_right_eq : splitChild? row30485Orientation.signs box30485_8_gram5_run0 0 0 5 6 (92793837699901) true = box30485_8_gram5_right := by decide +kernel

private def box30485_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram5_left.bind (run row30485Orientation.signs 32 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5b475a375b29495749274a964a56497549254754274b9b7a996a754b642b692b582b5b865b465ba64a9649654b86095b7b497b475b762b052b7a9b765b2655062))).map Grid.toRows)
private def box30485_8_gram6_run0 : Option (Grid 12) := box30485_8_gram6_run0Rows.map Grid.ofRows
private theorem box30485_8_gram6_run0_eq : (box30485_8_gram5_left.bind (run row30485Orientation.signs 32 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5b475a375b29495749274a964a56497549254754274b9b7a996a754b642b692b582b5b865b465ba64a9649654b86095b7b497b475b762b052b7a9b765b2655062)) = box30485_8_gram6_run0 := by decide +kernel

private def box30485_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram6_run0.bind (run row30485Orientation.signs 32 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5))).map Grid.toRows)
private def box30485_8_gram6_run32 : Option (Grid 12) := box30485_8_gram6_run32Rows.map Grid.ofRows
private theorem box30485_8_gram6_run32_eq : (box30485_8_gram6_run0.bind (run row30485Orientation.signs 32 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5)) = box30485_8_gram6_run32 := by decide +kernel

private def box30485_8_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram6_run32.bind (run row30485Orientation.signs 32 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542))).map Grid.toRows)
private def box30485_8_gram6_run64 : Option (Grid 12) := box30485_8_gram6_run64Rows.map Grid.ofRows
private theorem box30485_8_gram6_run64_eq : (box30485_8_gram6_run32.bind (run row30485Orientation.signs 32 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542)) = box30485_8_gram6_run64 := by decide +kernel

private def box30485_8_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram6_run64.bind (run row30485Orientation.signs 14 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a96497548793))).map Grid.toRows)
private def box30485_8_gram6_run96 : Option (Grid 12) := box30485_8_gram6_run96Rows.map Grid.ofRows
private theorem box30485_8_gram6_run96_eq : (box30485_8_gram6_run64.bind (run row30485Orientation.signs 14 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a96497548793)) = box30485_8_gram6_run96 := by decide +kernel

private theorem box30485_8_gram6_run : box30485_8_gram5_left.bind (run row30485Orientation.signs 110 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5b475a375b29495749274a964a56497549254754274b9b7a996a754b642b692b582b5b865b465ba64a9649654b86095b7b497b475b762b052b7a9b765b2655062) = box30485_8_gram6_run96 :=
  run_from_eq row30485Orientation.signs 32 78 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5b475a375b29495749274a964a56497549254754274b9b7a996a754b642b692b582b5b865b465ba64a9649654b86095b7b497b475b762b052b7a9b765b2655062 box30485_8_gram6_run0_eq (run_from_eq row30485Orientation.signs 32 46 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5 box30485_8_gram6_run32_eq (run_from_eq row30485Orientation.signs 32 14 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542 box30485_8_gram6_run64_eq (box30485_8_gram6_run96_eq)))

def box30485_8_gram6 : Tree 12 := .close 110 0xb3a8b398b8a798a7b3a7a397a38787b5b8959574ba64a964975487939873a392b7629842974287427542983274b9b7a9b2a995b796a7b497a297329754b642b687b596b592b5b4759574a27492743274a964975482543254b7627542b7a995b796a754b642b696b5b79574954395b47543758465b29495749274ba64a96497549654925484a2b762754274b9b7a953a895b796a7a29742b692b584a5b475a375b29495749274a964a56497549254754274b9b7a996a754b642b692b582b5b865b465ba64a9649654b86095b7b497b475b762b052b7a9b765b2655062
private theorem box30485_8_gram6_checked : box30485_8_gram6.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box30485_8_gram6_run (by decide +kernel)

private def box30485_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram5_right.bind (run row30485Orientation.signs 30 0x52b9b2a9a9b795b7ba97a29792b696b595749274a964b7547562b742b7a976a995b7b49796b5b475b7949574a9647654b7627562b45295b696b5b265))).map Grid.toRows)
private def box30485_8_gram7_run0 : Option (Grid 12) := box30485_8_gram7_run0Rows.map Grid.ofRows
private theorem box30485_8_gram7_run0_eq : (box30485_8_gram5_right.bind (run row30485Orientation.signs 30 0x52b9b2a9a9b795b7ba97a29792b696b595749274a964b7547562b742b7a976a995b7b49796b5b475b7949574a9647654b7627562b45295b696b5b265)) = box30485_8_gram7_run0 := by decide +kernel

private theorem box30485_8_gram7_run : box30485_8_gram5_right.bind (run row30485Orientation.signs 30 0x52b9b2a9a9b795b7ba97a29792b696b595749274a964b7547562b742b7a976a995b7b49796b5b475b7949574a9647654b7627562b45295b696b5b265) = box30485_8_gram7_run0 :=
  box30485_8_gram7_run0_eq

def box30485_8_gram7 : Tree 12 := .close 30 0x52b9b2a9a9b795b7ba97a29792b696b595749274a964b7547562b742b7a976a995b7b49796b5b475b7949574a9647654b7627562b45295b696b5b265
private theorem box30485_8_gram7_checked : box30485_8_gram7.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box30485_8_gram7_run (by decide +kernel)

def box30485_8_gram5 : Tree 12 := .split 5 0x95b6925496a795747654 5 6 (92793837699901) box30485_8_gram6 box30485_8_gram7
private theorem box30485_8_gram5_checked : box30485_8_gram5.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box30485_8_gram5_run box30485_8_gram5_left_eq box30485_8_gram5_right_eq box30485_8_gram6_checked box30485_8_gram7_checked

private def box30485_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram4_right.bind (run row30485Orientation.signs 32 0x5410407550747054405254714071745150417120407571547054547174517541504171207154705440725471745171202160215070626052504176504072705440515041))).map Grid.toRows)
private def box30485_8_gram8_run0 : Option (Grid 12) := box30485_8_gram8_run0Rows.map Grid.ofRows
private theorem box30485_8_gram8_run0_eq : (box30485_8_gram4_right.bind (run row30485Orientation.signs 32 0x5410407550747054405254714071745150417120407571547054547174517541504171207154705440725471745171202160215070626052504176504072705440515041)) = box30485_8_gram8_run0 := by decide +kernel

private def box30485_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram8_run0.bind (run row30485Orientation.signs 2 0x54104075))).map Grid.toRows)
private def box30485_8_gram8_run32 : Option (Grid 12) := box30485_8_gram8_run32Rows.map Grid.ofRows
private theorem box30485_8_gram8_run32_eq : (box30485_8_gram8_run0.bind (run row30485Orientation.signs 2 0x54104075)) = box30485_8_gram8_run32 := by decide +kernel

private theorem box30485_8_gram8_run : box30485_8_gram4_right.bind (run row30485Orientation.signs 34 0x5410407550747054405254714071745150417120407571547054547174517541504171207154705440725471745171202160215070626052504176504072705440515041) = box30485_8_gram8_run32 :=
  run_from_eq row30485Orientation.signs 32 2 0x5410407550747054405254714071745150417120407571547054547174517541504171207154705440725471745171202160215070626052504176504072705440515041 box30485_8_gram8_run0_eq (box30485_8_gram8_run32_eq)

def box30485_8_gram8 : Tree 12 := .close 34 0x5410407550747054405254714071745150417120407571547054547174517541504171207154705440725471745171202160215070626052504176504072705440515041
private theorem box30485_8_gram8_checked : box30485_8_gram8.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box30485_8_gram8_run (by decide +kernel)

def box30485_8_gram4 : Tree 12 := .split 4 0x4072706550615086 4 5 (60673682656508) box30485_8_gram5 box30485_8_gram8
private theorem box30485_8_gram4_checked : box30485_8_gram4.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30485_8_gram4_run box30485_8_gram4_left_eq box30485_8_gram4_right_eq box30485_8_gram5_checked box30485_8_gram8_checked

def box30485_8_gram2 : Tree 12 := .split 0 0x0 5 6 (70713971665908) box30485_8_gram3 box30485_8_gram4
private theorem box30485_8_gram2_checked : box30485_8_gram2.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30485_8_gram2_run box30485_8_gram2_left_eq box30485_8_gram2_right_eq box30485_8_gram3_checked box30485_8_gram4_checked

private def box30485_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram1_right.bind (run row30485Orientation.signs 6 0x742070654072705240515041))).map Grid.toRows)
private def box30485_8_gram9_run0 : Option (Grid 12) := box30485_8_gram9_run0Rows.map Grid.ofRows
private theorem box30485_8_gram9_run0_eq : (box30485_8_gram1_right.bind (run row30485Orientation.signs 6 0x742070654072705240515041)) = box30485_8_gram9_run0 := by decide +kernel

private theorem box30485_8_gram9_run : box30485_8_gram1_right.bind (run row30485Orientation.signs 6 0x742070654072705240515041) = box30485_8_gram9_run0 :=
  box30485_8_gram9_run0_eq

def box30485_8_gram9 : Tree 12 := .close 6 0x742070654072705240515041
private theorem box30485_8_gram9_checked : box30485_8_gram9.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30485_8_gram9_run (by decide +kernel)

def box30485_8_gram1 : Tree 12 := .split 5 0x4072b265706550627652 4 5 (99116330914925) box30485_8_gram2 box30485_8_gram9
private theorem box30485_8_gram1_checked : box30485_8_gram1.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30485_8_gram1_run box30485_8_gram1_left_eq box30485_8_gram1_right_eq box30485_8_gram2_checked box30485_8_gram9_checked

private def box30485_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram0_right.bind (run row30485Orientation.signs 2 0x76a55461))).map Grid.toRows)
private def box30485_8_gram10_run0 : Option (Grid 12) := box30485_8_gram10_run0Rows.map Grid.ofRows
private theorem box30485_8_gram10_run0_eq : (box30485_8_gram0_right.bind (run row30485Orientation.signs 2 0x76a55461)) = box30485_8_gram10_run0 := by decide +kernel

private theorem box30485_8_gram10_run : box30485_8_gram0_right.bind (run row30485Orientation.signs 2 0x76a55461) = box30485_8_gram10_run0 :=
  box30485_8_gram10_run0_eq

private def box30485_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram10_run0 0 0 4 5 (77981459857480) false).map Grid.toRows)
private def box30485_8_gram10_left : Option (Grid 12) := box30485_8_gram10_leftRows.map Grid.ofRows
private theorem box30485_8_gram10_left_eq : splitChild? row30485Orientation.signs box30485_8_gram10_run0 0 0 4 5 (77981459857480) false = box30485_8_gram10_left := by decide +kernel

private def box30485_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram10_run0 0 0 4 5 (77981459857480) true).map Grid.toRows)
private def box30485_8_gram10_right : Option (Grid 12) := box30485_8_gram10_rightRows.map Grid.ofRows
private theorem box30485_8_gram10_right_eq : splitChild? row30485Orientation.signs box30485_8_gram10_run0 0 0 4 5 (77981459857480) true = box30485_8_gram10_right := by decide +kernel

private def box30485_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram10_left.bind (run row30485Orientation.signs 6 0x96a7769496a792549574a564))).map Grid.toRows)
private def box30485_8_gram11_run0 : Option (Grid 12) := box30485_8_gram11_run0Rows.map Grid.ofRows
private theorem box30485_8_gram11_run0_eq : (box30485_8_gram10_left.bind (run row30485Orientation.signs 6 0x96a7769496a792549574a564)) = box30485_8_gram11_run0 := by decide +kernel

private theorem box30485_8_gram11_run : box30485_8_gram10_left.bind (run row30485Orientation.signs 6 0x96a7769496a792549574a564) = box30485_8_gram11_run0 :=
  box30485_8_gram11_run0_eq

private def box30485_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram11_run0 0 0 5 6 (143594866471923) false).map Grid.toRows)
private def box30485_8_gram11_left : Option (Grid 12) := box30485_8_gram11_leftRows.map Grid.ofRows
private theorem box30485_8_gram11_left_eq : splitChild? row30485Orientation.signs box30485_8_gram11_run0 0 0 5 6 (143594866471923) false = box30485_8_gram11_left := by decide +kernel

private def box30485_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_8_gram11_run0 0 0 5 6 (143594866471923) true).map Grid.toRows)
private def box30485_8_gram11_right : Option (Grid 12) := box30485_8_gram11_rightRows.map Grid.ofRows
private theorem box30485_8_gram11_right_eq : splitChild? row30485Orientation.signs box30485_8_gram11_run0 0 0 5 6 (143594866471923) true = box30485_8_gram11_right := by decide +kernel

private def box30485_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram11_left.bind (run row30485Orientation.signs 16 0x42b942979274b4a27492974292ba92a7a29792baa29792baa29792b6a2b5b265))).map Grid.toRows)
private def box30485_8_gram12_run0 : Option (Grid 12) := box30485_8_gram12_run0Rows.map Grid.ofRows
private theorem box30485_8_gram12_run0_eq : (box30485_8_gram11_left.bind (run row30485Orientation.signs 16 0x42b942979274b4a27492974292ba92a7a29792baa29792baa29792b6a2b5b265)) = box30485_8_gram12_run0 := by decide +kernel

private theorem box30485_8_gram12_run : box30485_8_gram11_left.bind (run row30485Orientation.signs 16 0x42b942979274b4a27492974292ba92a7a29792baa29792baa29792b6a2b5b265) = box30485_8_gram12_run0 :=
  box30485_8_gram12_run0_eq

def box30485_8_gram12 : Tree 12 := .close 16 0x42b942979274b4a27492974292ba92a7a29792baa29792baa29792b6a2b5b265
private theorem box30485_8_gram12_checked : box30485_8_gram12.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box30485_8_gram12_run (by decide +kernel)

private def box30485_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram11_right.bind (run row30485Orientation.signs 2 0x82108165))).map Grid.toRows)
private def box30485_8_gram13_run0 : Option (Grid 12) := box30485_8_gram13_run0Rows.map Grid.ofRows
private theorem box30485_8_gram13_run0_eq : (box30485_8_gram11_right.bind (run row30485Orientation.signs 2 0x82108165)) = box30485_8_gram13_run0 := by decide +kernel

private theorem box30485_8_gram13_run : box30485_8_gram11_right.bind (run row30485Orientation.signs 2 0x82108165) = box30485_8_gram13_run0 :=
  box30485_8_gram13_run0_eq

def box30485_8_gram13 : Tree 12 := .close 2 0x82108165
private theorem box30485_8_gram13_checked : box30485_8_gram13.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box30485_8_gram13_run (by decide +kernel)

def box30485_8_gram11 : Tree 12 := .split 6 0x96a7769496a792549574a564 5 6 (143594866471923) box30485_8_gram12 box30485_8_gram13
private theorem box30485_8_gram11_checked : box30485_8_gram11.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box30485_8_gram11_run box30485_8_gram11_left_eq box30485_8_gram11_right_eq box30485_8_gram12_checked box30485_8_gram13_checked

private def box30485_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_8_gram10_right.bind (run row30485Orientation.signs 10 0xb652b2a9a29792b6b26565a49274a96496549254))).map Grid.toRows)
private def box30485_8_gram14_run0 : Option (Grid 12) := box30485_8_gram14_run0Rows.map Grid.ofRows
private theorem box30485_8_gram14_run0_eq : (box30485_8_gram10_right.bind (run row30485Orientation.signs 10 0xb652b2a9a29792b6b26565a49274a96496549254)) = box30485_8_gram14_run0 := by decide +kernel

private theorem box30485_8_gram14_run : box30485_8_gram10_right.bind (run row30485Orientation.signs 10 0xb652b2a9a29792b6b26565a49274a96496549254) = box30485_8_gram14_run0 :=
  box30485_8_gram14_run0_eq

def box30485_8_gram14 : Tree 12 := .close 10 0xb652b2a9a29792b6b26565a49274a96496549254
private theorem box30485_8_gram14_checked : box30485_8_gram14.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box30485_8_gram14_run (by decide +kernel)

def box30485_8_gram10 : Tree 12 := .split 2 0x76a55461 4 5 (77981459857480) box30485_8_gram11 box30485_8_gram14
private theorem box30485_8_gram10_checked : box30485_8_gram10.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_8_gram10_run box30485_8_gram10_left_eq box30485_8_gram10_right_eq box30485_8_gram11_checked box30485_8_gram14_checked

def box30485_8_gram0 : Tree 12 := .split 1 0xa274 5 6 (114873703733894) box30485_8_gram1 box30485_8_gram10
private theorem box30485_8_gram0_checked : box30485_8_gram0.checkToFrom row30485Orientation.signs (fun _ => false) box30485_8_start = true :=
  Tree.checkToFrom_split_eq box30485_8_gram0_run box30485_8_gram0_left_eq box30485_8_gram0_right_eq box30485_8_gram1_checked box30485_8_gram10_checked

def box30485_8 : CoherenceTree 12 := .box box30485_8_gram0

theorem box30485_8_checked : box30485_8.withAngles row30485Pattern row30485Orientation.signs row30485Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30485Pattern) (s := row30485Orientation.signs) (cuts := row30485Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30485_8_gram0)
    box30485_8_start_eq box30485_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
