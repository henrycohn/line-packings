module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_19_gram92_run : box19941_19_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram10_right

private def box19941_19_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram10_right 0 0 1 11 (46813935644152) false).map Grid.toRows)
private def box19941_19_gram92_left : Option (Grid 12) := box19941_19_gram92_leftRows.map Grid.ofRows
private theorem box19941_19_gram92_left_eq : splitChild? row19941Orientation.signs box19941_19_gram10_right 0 0 1 11 (46813935644152) false = box19941_19_gram92_left := by decide +kernel

private def box19941_19_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram10_right 0 0 1 11 (46813935644152) true).map Grid.toRows)
private def box19941_19_gram92_right : Option (Grid 12) := box19941_19_gram92_rightRows.map Grid.ofRows
private theorem box19941_19_gram92_right_eq : splitChild? row19941Orientation.signs box19941_19_gram10_right 0 0 1 11 (46813935644152) true = box19941_19_gram92_right := by decide +kernel

private def box19941_19_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram92_left.bind (run row19941Orientation.signs 5 0x74baa1b4b652b251b731))).map Grid.toRows)
private def box19941_19_gram93_run0 : Option (Grid 12) := box19941_19_gram93_run0Rows.map Grid.ofRows
private theorem box19941_19_gram93_run0_eq : (box19941_19_gram92_left.bind (run row19941Orientation.signs 5 0x74baa1b4b652b251b731)) = box19941_19_gram93_run0 := by decide +kernel

private theorem box19941_19_gram93_run : box19941_19_gram92_left.bind (run row19941Orientation.signs 5 0x74baa1b4b652b251b731) = box19941_19_gram93_run0 :=
  box19941_19_gram93_run0_eq

private def box19941_19_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram93_run0 0 0 3 11 (-138624396537689) false).map Grid.toRows)
private def box19941_19_gram93_left : Option (Grid 12) := box19941_19_gram93_leftRows.map Grid.ofRows
private theorem box19941_19_gram93_left_eq : splitChild? row19941Orientation.signs box19941_19_gram93_run0 0 0 3 11 (-138624396537689) false = box19941_19_gram93_left := by decide +kernel

private def box19941_19_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram93_run0 0 0 3 11 (-138624396537689) true).map Grid.toRows)
private def box19941_19_gram93_right : Option (Grid 12) := box19941_19_gram93_rightRows.map Grid.ofRows
private theorem box19941_19_gram93_right_eq : splitChild? row19941Orientation.signs box19941_19_gram93_run0 0 0 3 11 (-138624396537689) true = box19941_19_gram93_right := by decide +kernel

private def box19941_19_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram93_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_19_gram94_run0 : Option (Grid 12) := box19941_19_gram94_run0Rows.map Grid.ofRows
private theorem box19941_19_gram94_run0_eq : (box19941_19_gram93_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174ba71ba74b1b731)) = box19941_19_gram94_run0 := by decide +kernel

private theorem box19941_19_gram94_run : box19941_19_gram93_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174ba71ba74b1b731) = box19941_19_gram94_run0 :=
  box19941_19_gram94_run0_eq

def box19941_19_gram94 : Tree 12 := .close 8 0xb7a474b1b7a1b74174ba71ba74b1b731
private theorem box19941_19_gram94_checked : box19941_19_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram93_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram94_run (by decide +kernel)

private theorem box19941_19_gram95_run : box19941_19_gram93_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram93_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram93_right

private def box19941_19_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram93_right 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram95_left : Option (Grid 12) := box19941_19_gram95_leftRows.map Grid.ofRows
private theorem box19941_19_gram95_left_eq : splitChild? row19941Orientation.signs box19941_19_gram93_right 0 0 4 11 (92719166090920) false = box19941_19_gram95_left := by decide +kernel

private def box19941_19_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram93_right 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram95_right : Option (Grid 12) := box19941_19_gram95_rightRows.map Grid.ofRows
private theorem box19941_19_gram95_right_eq : splitChild? row19941Orientation.signs box19941_19_gram93_right 0 0 4 11 (92719166090920) true = box19941_19_gram95_right := by decide +kernel

private def box19941_19_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram95_left.bind (run row19941Orientation.signs 9 0x43b781b787b371b374b1b7a1a1b4b7a474b1))).map Grid.toRows)
private def box19941_19_gram96_run0 : Option (Grid 12) := box19941_19_gram96_run0Rows.map Grid.ofRows
private theorem box19941_19_gram96_run0_eq : (box19941_19_gram95_left.bind (run row19941Orientation.signs 9 0x43b781b787b371b374b1b7a1a1b4b7a474b1)) = box19941_19_gram96_run0 := by decide +kernel

private theorem box19941_19_gram96_run : box19941_19_gram95_left.bind (run row19941Orientation.signs 9 0x43b781b787b371b374b1b7a1a1b4b7a474b1) = box19941_19_gram96_run0 :=
  box19941_19_gram96_run0_eq

private def box19941_19_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram96_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram96_left : Option (Grid 12) := box19941_19_gram96_leftRows.map Grid.ofRows
private theorem box19941_19_gram96_left_eq : splitChild? row19941Orientation.signs box19941_19_gram96_run0 0 0 1 11 (35337628032460) false = box19941_19_gram96_left := by decide +kernel

private def box19941_19_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram96_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram96_right : Option (Grid 12) := box19941_19_gram96_rightRows.map Grid.ofRows
private theorem box19941_19_gram96_right_eq : splitChild? row19941Orientation.signs box19941_19_gram96_run0 0 0 1 11 (35337628032460) true = box19941_19_gram96_right := by decide +kernel

private def box19941_19_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram96_left.bind (run row19941Orientation.signs 9 0xb7a175ba71b3b073a5b1b7a1a1b454b1b731))).map Grid.toRows)
private def box19941_19_gram97_run0 : Option (Grid 12) := box19941_19_gram97_run0Rows.map Grid.ofRows
private theorem box19941_19_gram97_run0_eq : (box19941_19_gram96_left.bind (run row19941Orientation.signs 9 0xb7a175ba71b3b073a5b1b7a1a1b454b1b731)) = box19941_19_gram97_run0 := by decide +kernel

private theorem box19941_19_gram97_run : box19941_19_gram96_left.bind (run row19941Orientation.signs 9 0xb7a175ba71b3b073a5b1b7a1a1b454b1b731) = box19941_19_gram97_run0 :=
  box19941_19_gram97_run0_eq

private def box19941_19_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram97_run0 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram97_left : Option (Grid 12) := box19941_19_gram97_leftRows.map Grid.ofRows
private theorem box19941_19_gram97_left_eq : splitChild? row19941Orientation.signs box19941_19_gram97_run0 0 0 3 11 (-127148088925997) false = box19941_19_gram97_left := by decide +kernel

private def box19941_19_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram97_run0 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram97_right : Option (Grid 12) := box19941_19_gram97_rightRows.map Grid.ofRows
private theorem box19941_19_gram97_right_eq : splitChild? row19941Orientation.signs box19941_19_gram97_run0 0 0 3 11 (-127148088925997) true = box19941_19_gram97_right := by decide +kernel

private def box19941_19_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram97_left.bind (run row19941Orientation.signs 32 0x85768694653263406430649884b78675637586946052653260b1b7a1b671507161b0643075ba85b784b7a1b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031))).map Grid.toRows)
private def box19941_19_gram98_run0 : Option (Grid 12) := box19941_19_gram98_run0Rows.map Grid.ofRows
private theorem box19941_19_gram98_run0_eq : (box19941_19_gram97_left.bind (run row19941Orientation.signs 32 0x85768694653263406430649884b78675637586946052653260b1b7a1b671507161b0643075ba85b784b7a1b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031)) = box19941_19_gram98_run0 := by decide +kernel

private def box19941_19_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram98_run0.bind (run row19941Orientation.signs 16 0x85768694653263406430649884b78675637586946052653260b1b7a1b6715071))).map Grid.toRows)
private def box19941_19_gram98_run32 : Option (Grid 12) := box19941_19_gram98_run32Rows.map Grid.ofRows
private theorem box19941_19_gram98_run32_eq : (box19941_19_gram98_run0.bind (run row19941Orientation.signs 16 0x85768694653263406430649884b78675637586946052653260b1b7a1b6715071)) = box19941_19_gram98_run32 := by decide +kernel

private theorem box19941_19_gram98_run : box19941_19_gram97_left.bind (run row19941Orientation.signs 48 0x85768694653263406430649884b78675637586946052653260b1b7a1b671507161b0643075ba85b784b7a1b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031) = box19941_19_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x85768694653263406430649884b78675637586946052653260b1b7a1b671507161b0643075ba85b784b7a1b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031 box19941_19_gram98_run0_eq (box19941_19_gram98_run32_eq)

def box19941_19_gram98 : Tree 12 := .close 48 0x85768694653263406430649884b78675637586946052653260b1b7a1b671507161b0643075ba85b784b7a1b76375617587b371b360526532a5b174b163b160b140b1b7a1b671507161b075ba74baa1b7617571b3b07343b170b1b671b731b031
private theorem box19941_19_gram98_checked : box19941_19_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram98_run (by decide +kernel)

private def box19941_19_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram97_right.bind (run row19941Orientation.signs 32 0x63752153b0526532b2103210637521536532637565326375653232106375653221b06375b0526532637565326320b21075ba6052653285b1b7a165715041803181b371b340b1b031))).map Grid.toRows)
private def box19941_19_gram99_run0 : Option (Grid 12) := box19941_19_gram99_run0Rows.map Grid.ofRows
private theorem box19941_19_gram99_run0_eq : (box19941_19_gram97_right.bind (run row19941Orientation.signs 32 0x63752153b0526532b2103210637521536532637565326375653232106375653221b06375b0526532637565326320b21075ba6052653285b1b7a165715041803181b371b340b1b031)) = box19941_19_gram99_run0 := by decide +kernel

private def box19941_19_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram99_run0.bind (run row19941Orientation.signs 4 0x63752153b0526532))).map Grid.toRows)
private def box19941_19_gram99_run32 : Option (Grid 12) := box19941_19_gram99_run32Rows.map Grid.ofRows
private theorem box19941_19_gram99_run32_eq : (box19941_19_gram99_run0.bind (run row19941Orientation.signs 4 0x63752153b0526532)) = box19941_19_gram99_run32 := by decide +kernel

private theorem box19941_19_gram99_run : box19941_19_gram97_right.bind (run row19941Orientation.signs 36 0x63752153b0526532b2103210637521536532637565326375653232106375653221b06375b0526532637565326320b21075ba6052653285b1b7a165715041803181b371b340b1b031) = box19941_19_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x63752153b0526532b2103210637521536532637565326375653232106375653221b06375b0526532637565326320b21075ba6052653285b1b7a165715041803181b371b340b1b031 box19941_19_gram99_run0_eq (box19941_19_gram99_run32_eq)

private def box19941_19_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram99_run32 0 0 4 11 (81242858479228) false).map Grid.toRows)
private def box19941_19_gram99_left : Option (Grid 12) := box19941_19_gram99_leftRows.map Grid.ofRows
private theorem box19941_19_gram99_left_eq : splitChild? row19941Orientation.signs box19941_19_gram99_run32 0 0 4 11 (81242858479228) false = box19941_19_gram99_left := by decide +kernel

private def box19941_19_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram99_run32 0 0 4 11 (81242858479228) true).map Grid.toRows)
private def box19941_19_gram99_right : Option (Grid 12) := box19941_19_gram99_rightRows.map Grid.ofRows
private theorem box19941_19_gram99_right_eq : splitChild? row19941Orientation.signs box19941_19_gram99_run32 0 0 4 11 (81242858479228) true = box19941_19_gram99_right := by decide +kernel

private def box19941_19_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram99_left.bind (run row19941Orientation.signs 32 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b210321075ba649886756375869487b371b3b0732153605265326032a5b170b140b1b7a1504121b0643032106375a1b484b3b0526532603254b143b140b121b0b2103210))).map Grid.toRows)
private def box19941_19_gram100_run0 : Option (Grid 12) := box19941_19_gram100_run0Rows.map Grid.ofRows
private theorem box19941_19_gram100_run0_eq : (box19941_19_gram99_left.bind (run row19941Orientation.signs 32 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b210321075ba649886756375869487b371b3b0732153605265326032a5b170b140b1b7a1504121b0643032106375a1b484b3b0526532603254b143b140b121b0b2103210)) = box19941_19_gram100_run0 := by decide +kernel

private def box19941_19_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram100_run0.bind (run row19941Orientation.signs 32 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b2103210))).map Grid.toRows)
private def box19941_19_gram100_run32 : Option (Grid 12) := box19941_19_gram100_run32Rows.map Grid.ofRows
private theorem box19941_19_gram100_run32_eq : (box19941_19_gram100_run0.bind (run row19941Orientation.signs 32 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b2103210)) = box19941_19_gram100_run32 := by decide +kernel

private def box19941_19_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram100_run32.bind (run row19941Orientation.signs 1 0x6430))).map Grid.toRows)
private def box19941_19_gram100_run64 : Option (Grid 12) := box19941_19_gram100_run64Rows.map Grid.ofRows
private theorem box19941_19_gram100_run64_eq : (box19941_19_gram100_run32.bind (run row19941Orientation.signs 1 0x6430)) = box19941_19_gram100_run64 := by decide +kernel

private theorem box19941_19_gram100_run : box19941_19_gram99_left.bind (run row19941Orientation.signs 65 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b210321075ba649886756375869487b371b3b0732153605265326032a5b170b140b1b7a1504121b0643032106375a1b484b3b0526532603254b143b140b121b0b2103210) = box19941_19_gram100_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b210321075ba649886756375869487b371b3b0732153605265326032a5b170b140b1b7a1504121b0643032106375a1b484b3b0526532603254b143b140b121b0b2103210 box19941_19_gram100_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b2103210 box19941_19_gram100_run32_eq (box19941_19_gram100_run64_eq))

def box19941_19_gram100 : Tree 12 := .close 65 0x643043b86498849686756375869487b360436052653240b1b7a150416430321075ba6498608586756375869487b371b3b073b052653240b1b7a121b06430b210321075ba649886756375869487b371b3b0732153605265326032a5b170b140b1b7a1504121b0643032106375a1b484b3b0526532603254b143b140b121b0b2103210
private theorem box19941_19_gram100_checked : box19941_19_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram99_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram100_run (by decide +kernel)

private def box19941_19_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram99_right.bind (run row19941Orientation.signs 30 0x64988496867586946532643075ba649885b78675637575b4869487b3605265326032a5b1b7a150413240643074baa1b484b3425374b154b143b140b1))).map Grid.toRows)
private def box19941_19_gram101_run0 : Option (Grid 12) := box19941_19_gram101_run0Rows.map Grid.ofRows
private theorem box19941_19_gram101_run0_eq : (box19941_19_gram99_right.bind (run row19941Orientation.signs 30 0x64988496867586946532643075ba649885b78675637575b4869487b3605265326032a5b1b7a150413240643074baa1b484b3425374b154b143b140b1)) = box19941_19_gram101_run0 := by decide +kernel

private theorem box19941_19_gram101_run : box19941_19_gram99_right.bind (run row19941Orientation.signs 30 0x64988496867586946532643075ba649885b78675637575b4869487b3605265326032a5b1b7a150413240643074baa1b484b3425374b154b143b140b1) = box19941_19_gram101_run0 :=
  box19941_19_gram101_run0_eq

def box19941_19_gram101 : Tree 12 := .close 30 0x64988496867586946532643075ba649885b78675637575b4869487b3605265326032a5b1b7a150413240643074baa1b484b3425374b154b143b140b1
private theorem box19941_19_gram101_checked : box19941_19_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram99_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram101_run (by decide +kernel)

def box19941_19_gram99 : Tree 12 := .split 36 0x63752153b0526532b2103210637521536532637565326375653232106375653221b06375b0526532637565326320b21075ba6052653285b1b7a165715041803181b371b340b1b031 4 11 (81242858479228) box19941_19_gram100 box19941_19_gram101
private theorem box19941_19_gram99_checked : box19941_19_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram99_run box19941_19_gram99_left_eq box19941_19_gram99_right_eq box19941_19_gram100_checked box19941_19_gram101_checked

def box19941_19_gram97 : Tree 12 := .split 9 0xb7a175ba71b3b073a5b1b7a1a1b454b1b731 3 11 (-127148088925997) box19941_19_gram98 box19941_19_gram99
private theorem box19941_19_gram97_checked : box19941_19_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram97_run box19941_19_gram97_left_eq box19941_19_gram97_right_eq box19941_19_gram98_checked box19941_19_gram99_checked

private def box19941_19_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram96_right.bind (run row19941Orientation.signs 32 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b07372536052653275b174b163b170b150b140b1b7a1b671657153714351405164b061b075ba74ba617575b4a1b450b471b3b073a5b154b143b170b1b7a1b671b051b731))).map Grid.toRows)
private def box19941_19_gram102_run0 : Option (Grid 12) := box19941_19_gram102_run0Rows.map Grid.ofRows
private theorem box19941_19_gram102_run0_eq : (box19941_19_gram96_right.bind (run row19941Orientation.signs 32 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b07372536052653275b174b163b170b150b140b1b7a1b671657153714351405164b061b075ba74ba617575b4a1b450b471b3b073a5b154b143b170b1b7a1b671b051b731)) = box19941_19_gram102_run0 := by decide +kernel

private def box19941_19_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram102_run0.bind (run row19941Orientation.signs 30 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b0737253))).map Grid.toRows)
private def box19941_19_gram102_run32 : Option (Grid 12) := box19941_19_gram102_run32Rows.map Grid.ofRows
private theorem box19941_19_gram102_run32_eq : (box19941_19_gram102_run0.bind (run row19941Orientation.signs 30 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b0737253)) = box19941_19_gram102_run32 := by decide +kernel

private theorem box19941_19_gram102_run : box19941_19_gram96_right.bind (run row19941Orientation.signs 62 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b07372536052653275b174b163b170b150b140b1b7a1b671657153714351405164b061b075ba74ba617575b4a1b450b471b3b073a5b154b143b170b1b7a1b671b051b731) = box19941_19_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b07372536052653275b174b163b170b150b140b1b7a1b671657153714351405164b061b075ba74ba617575b4a1b450b471b3b073a5b154b143b170b1b7a1b671b051b731 box19941_19_gram102_run0_eq (box19941_19_gram102_run32_eq)

def box19941_19_gram102 : Tree 12 := .close 62 0x64306498849686756475637586946052653275b174b160b150b140b1b7a1b67184b061b03240643085b7427642b564756375617571b487b3b07372536052653275b174b163b170b150b140b1b7a1b671657153714351405164b061b075ba74ba617575b4a1b450b471b3b073a5b154b143b170b1b7a1b671b051b731
private theorem box19941_19_gram102_checked : box19941_19_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram102_run (by decide +kernel)

def box19941_19_gram96 : Tree 12 := .split 9 0x43b781b787b371b374b1b7a1a1b4b7a474b1 1 11 (35337628032460) box19941_19_gram97 box19941_19_gram102
private theorem box19941_19_gram96_checked : box19941_19_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram96_run box19941_19_gram96_left_eq box19941_19_gram96_right_eq box19941_19_gram97_checked box19941_19_gram102_checked

private def box19941_19_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram95_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_19_gram103_run0 : Option (Grid 12) := box19941_19_gram103_run0Rows.map Grid.ofRows
private theorem box19941_19_gram103_run0_eq : (box19941_19_gram95_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4)) = box19941_19_gram103_run0 := by decide +kernel

private theorem box19941_19_gram103_run : box19941_19_gram95_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4) = box19941_19_gram103_run0 :=
  box19941_19_gram103_run0_eq

private def box19941_19_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram103_run0 0 0 1 11 (35337628032460) false).map Grid.toRows)
private def box19941_19_gram103_left : Option (Grid 12) := box19941_19_gram103_leftRows.map Grid.ofRows
private theorem box19941_19_gram103_left_eq : splitChild? row19941Orientation.signs box19941_19_gram103_run0 0 0 1 11 (35337628032460) false = box19941_19_gram103_left := by decide +kernel

private def box19941_19_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram103_run0 0 0 1 11 (35337628032460) true).map Grid.toRows)
private def box19941_19_gram103_right : Option (Grid 12) := box19941_19_gram103_rightRows.map Grid.ofRows
private theorem box19941_19_gram103_right_eq : splitChild? row19941Orientation.signs box19941_19_gram103_run0 0 0 1 11 (35337628032460) true = box19941_19_gram103_right := by decide +kernel

private def box19941_19_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram103_left.bind (run row19941Orientation.signs 32 0x64306375605265325041324085b7637542532153653270b140b1324075ba637587b371b3b073653270b140b1b7a1637575b471b3b0736532a5b174b170b1b7a174ba81b7a1b487b3b073425354b143b1b731b031))).map Grid.toRows)
private def box19941_19_gram104_run0 : Option (Grid 12) := box19941_19_gram104_run0Rows.map Grid.ofRows
private theorem box19941_19_gram104_run0_eq : (box19941_19_gram103_left.bind (run row19941Orientation.signs 32 0x64306375605265325041324085b7637542532153653270b140b1324075ba637587b371b3b073653270b140b1b7a1637575b471b3b0736532a5b174b170b1b7a174ba81b7a1b487b3b073425354b143b1b731b031)) = box19941_19_gram104_run0 := by decide +kernel

private def box19941_19_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram104_run0.bind (run row19941Orientation.signs 10 0x64306375605265325041324085b7637542532153))).map Grid.toRows)
private def box19941_19_gram104_run32 : Option (Grid 12) := box19941_19_gram104_run32Rows.map Grid.ofRows
private theorem box19941_19_gram104_run32_eq : (box19941_19_gram104_run0.bind (run row19941Orientation.signs 10 0x64306375605265325041324085b7637542532153)) = box19941_19_gram104_run32 := by decide +kernel

private theorem box19941_19_gram104_run : box19941_19_gram103_left.bind (run row19941Orientation.signs 42 0x64306375605265325041324085b7637542532153653270b140b1324075ba637587b371b3b073653270b140b1b7a1637575b471b3b0736532a5b174b170b1b7a174ba81b7a1b487b3b073425354b143b1b731b031) = box19941_19_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x64306375605265325041324085b7637542532153653270b140b1324075ba637587b371b3b073653270b140b1b7a1637575b471b3b0736532a5b174b170b1b7a174ba81b7a1b487b3b073425354b143b1b731b031 box19941_19_gram104_run0_eq (box19941_19_gram104_run32_eq)

private def box19941_19_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram104_run32 0 0 3 11 (-127148088925997) false).map Grid.toRows)
private def box19941_19_gram104_left : Option (Grid 12) := box19941_19_gram104_leftRows.map Grid.ofRows
private theorem box19941_19_gram104_left_eq : splitChild? row19941Orientation.signs box19941_19_gram104_run32 0 0 3 11 (-127148088925997) false = box19941_19_gram104_left := by decide +kernel

private def box19941_19_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram104_run32 0 0 3 11 (-127148088925997) true).map Grid.toRows)
private def box19941_19_gram104_right : Option (Grid 12) := box19941_19_gram104_rightRows.map Grid.ofRows
private theorem box19941_19_gram104_right_eq : splitChild? row19941Orientation.signs box19941_19_gram104_run32 0 0 3 11 (-127148088925997) true = box19941_19_gram104_right := by decide +kernel

private def box19941_19_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram104_left.bind (run row19941Orientation.signs 4 0xb1a7a1b4b173b731))).map Grid.toRows)
private def box19941_19_gram105_run0 : Option (Grid 12) := box19941_19_gram105_run0Rows.map Grid.ofRows
private theorem box19941_19_gram105_run0_eq : (box19941_19_gram104_left.bind (run row19941Orientation.signs 4 0xb1a7a1b4b173b731)) = box19941_19_gram105_run0 := by decide +kernel

private theorem box19941_19_gram105_run : box19941_19_gram104_left.bind (run row19941Orientation.signs 4 0xb1a7a1b4b173b731) = box19941_19_gram105_run0 :=
  box19941_19_gram105_run0_eq

def box19941_19_gram105 : Tree 12 := .close 4 0xb1a7a1b4b173b731
private theorem box19941_19_gram105_checked : box19941_19_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram105_run (by decide +kernel)

private def box19941_19_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram104_right.bind (run row19941Orientation.signs 32 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b371b3725360436052653274b172b140b1b7a1b941504121b032406430b2106498a8b785b7867563758694918487b384b381b371b3b0734253653243b140b1b031))).map Grid.toRows)
private def box19941_19_gram106_run0 : Option (Grid 12) := box19941_19_gram106_run0Rows.map Grid.ofRows
private theorem box19941_19_gram106_run0_eq : (box19941_19_gram104_right.bind (run row19941Orientation.signs 32 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b371b3725360436052653274b172b140b1b7a1b941504121b032406430b2106498a8b785b7867563758694918487b384b381b371b3b0734253653243b140b1b031)) = box19941_19_gram106_run0 := by decide +kernel

private def box19941_19_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram106_run0.bind (run row19941Orientation.signs 29 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b3))).map Grid.toRows)
private def box19941_19_gram106_run32 : Option (Grid 12) := box19941_19_gram106_run32Rows.map Grid.ofRows
private theorem box19941_19_gram106_run32_eq : (box19941_19_gram106_run0.bind (run row19941Orientation.signs 29 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b3)) = box19941_19_gram106_run32 := by decide +kernel

private theorem box19941_19_gram106_run : box19941_19_gram104_right.bind (run row19941Orientation.signs 61 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b371b3725360436052653274b172b140b1b7a1b941504121b032406430b2106498a8b785b7867563758694918487b384b381b371b3b0734253653243b140b1b031) = box19941_19_gram106_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b371b3725360436052653274b172b140b1b7a1b941504121b032406430b2106498a8b785b7867563758694918487b384b381b371b3b0734253653243b140b1b031 box19941_19_gram106_run0_eq (box19941_19_gram106_run32_eq)

def box19941_19_gram106 : Tree 12 := .close 61 0x649884968695867587b384b3b453954353626532b7a15371954163403240643075ba93b8649885b7a1b7a5878496427686758694b974976487b371b3725360436052653274b172b140b1b7a1b941504121b032406430b2106498a8b785b7867563758694918487b384b381b371b3b0734253653243b140b1b031
private theorem box19941_19_gram106_checked : box19941_19_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram106_run (by decide +kernel)

def box19941_19_gram104 : Tree 12 := .split 42 0x64306375605265325041324085b7637542532153653270b140b1324075ba637587b371b3b073653270b140b1b7a1637575b471b3b0736532a5b174b170b1b7a174ba81b7a1b487b3b073425354b143b1b731b031 3 11 (-127148088925997) box19941_19_gram105 box19941_19_gram106
private theorem box19941_19_gram104_checked : box19941_19_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram103_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram104_run box19941_19_gram104_left_eq box19941_19_gram104_right_eq box19941_19_gram105_checked box19941_19_gram106_checked

private def box19941_19_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram103_right.bind (run row19941Orientation.signs 5 0x71b575b471b354b1b7a1))).map Grid.toRows)
private def box19941_19_gram107_run0 : Option (Grid 12) := box19941_19_gram107_run0Rows.map Grid.ofRows
private theorem box19941_19_gram107_run0_eq : (box19941_19_gram103_right.bind (run row19941Orientation.signs 5 0x71b575b471b354b1b7a1)) = box19941_19_gram107_run0 := by decide +kernel

private theorem box19941_19_gram107_run : box19941_19_gram103_right.bind (run row19941Orientation.signs 5 0x71b575b471b354b1b7a1) = box19941_19_gram107_run0 :=
  box19941_19_gram107_run0_eq

def box19941_19_gram107 : Tree 12 := .close 5 0x71b575b471b354b1b7a1
private theorem box19941_19_gram107_checked : box19941_19_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram107_run (by decide +kernel)

def box19941_19_gram103 : Tree 12 := .split 7 0x657143b771b374b1b7a174baa1b4 1 11 (35337628032460) box19941_19_gram104 box19941_19_gram107
private theorem box19941_19_gram103_checked : box19941_19_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram95_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram103_run box19941_19_gram103_left_eq box19941_19_gram103_right_eq box19941_19_gram104_checked box19941_19_gram107_checked

def box19941_19_gram95 : Tree 12 := .split 0 0x0 4 11 (92719166090920) box19941_19_gram96 box19941_19_gram103
private theorem box19941_19_gram95_checked : box19941_19_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram93_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram95_run box19941_19_gram95_left_eq box19941_19_gram95_right_eq box19941_19_gram96_checked box19941_19_gram103_checked

def box19941_19_gram93 : Tree 12 := .split 5 0x74baa1b4b652b251b731 3 11 (-138624396537689) box19941_19_gram94 box19941_19_gram95
private theorem box19941_19_gram93_checked : box19941_19_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_19_gram93_run box19941_19_gram93_left_eq box19941_19_gram93_right_eq box19941_19_gram94_checked box19941_19_gram95_checked

private def box19941_19_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram92_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_19_gram108_run0 : Option (Grid 12) := box19941_19_gram108_run0Rows.map Grid.ofRows
private theorem box19941_19_gram108_run0_eq : (box19941_19_gram92_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_19_gram108_run0 := by decide +kernel

private theorem box19941_19_gram108_run : box19941_19_gram92_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_19_gram108_run0 :=
  box19941_19_gram108_run0_eq

private def box19941_19_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram108_run0 0 0 3 11 (-138624396537689) false).map Grid.toRows)
private def box19941_19_gram108_left : Option (Grid 12) := box19941_19_gram108_leftRows.map Grid.ofRows
private theorem box19941_19_gram108_left_eq : splitChild? row19941Orientation.signs box19941_19_gram108_run0 0 0 3 11 (-138624396537689) false = box19941_19_gram108_left := by decide +kernel

private def box19941_19_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram108_run0 0 0 3 11 (-138624396537689) true).map Grid.toRows)
private def box19941_19_gram108_right : Option (Grid 12) := box19941_19_gram108_rightRows.map Grid.ofRows
private theorem box19941_19_gram108_right_eq : splitChild? row19941Orientation.signs box19941_19_gram108_run0 0 0 3 11 (-138624396537689) true = box19941_19_gram108_right := by decide +kernel

private def box19941_19_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram108_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b47174bab731))).map Grid.toRows)
private def box19941_19_gram109_run0 : Option (Grid 12) := box19941_19_gram109_run0Rows.map Grid.ofRows
private theorem box19941_19_gram109_run0_eq : (box19941_19_gram108_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b47174bab731)) = box19941_19_gram109_run0 := by decide +kernel

private theorem box19941_19_gram109_run : box19941_19_gram108_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b47174bab731) = box19941_19_gram109_run0 :=
  box19941_19_gram109_run0_eq

def box19941_19_gram109 : Tree 12 := .close 6 0xb1a7a1b471b4b47174bab731
private theorem box19941_19_gram109_checked : box19941_19_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram109_run (by decide +kernel)

private theorem box19941_19_gram110_run : box19941_19_gram108_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram108_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram108_right

private def box19941_19_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram108_right 0 0 4 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram110_left : Option (Grid 12) := box19941_19_gram110_leftRows.map Grid.ofRows
private theorem box19941_19_gram110_left_eq : splitChild? row19941Orientation.signs box19941_19_gram108_right 0 0 4 11 (92719166090920) false = box19941_19_gram110_left := by decide +kernel

private def box19941_19_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram108_right 0 0 4 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram110_right : Option (Grid 12) := box19941_19_gram110_rightRows.map Grid.ofRows
private theorem box19941_19_gram110_right_eq : splitChild? row19941Orientation.signs box19941_19_gram108_right 0 0 4 11 (92719166090920) true = box19941_19_gram110_right := by decide +kernel

private def box19941_19_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram110_left.bind (run row19941Orientation.signs 20 0xb74174b571b575b471b474b1b7a1b7a474b1b7a474b1b7a474b1b7a474b171baa1b4b7a474b154b1))).map Grid.toRows)
private def box19941_19_gram111_run0 : Option (Grid 12) := box19941_19_gram111_run0Rows.map Grid.ofRows
private theorem box19941_19_gram111_run0_eq : (box19941_19_gram110_left.bind (run row19941Orientation.signs 20 0xb74174b571b575b471b474b1b7a1b7a474b1b7a474b1b7a474b1b7a474b171baa1b4b7a474b154b1)) = box19941_19_gram111_run0 := by decide +kernel

private theorem box19941_19_gram111_run : box19941_19_gram110_left.bind (run row19941Orientation.signs 20 0xb74174b571b575b471b474b1b7a1b7a474b1b7a474b1b7a474b1b7a474b171baa1b4b7a474b154b1) = box19941_19_gram111_run0 :=
  box19941_19_gram111_run0_eq

def box19941_19_gram111 : Tree 12 := .close 20 0xb74174b571b575b471b474b1b7a1b7a474b1b7a474b1b7a474b1b7a474b171baa1b4b7a474b154b1
private theorem box19941_19_gram111_checked : box19941_19_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram111_run (by decide +kernel)

private def box19941_19_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram110_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_19_gram112_run0 : Option (Grid 12) := box19941_19_gram112_run0Rows.map Grid.ofRows
private theorem box19941_19_gram112_run0_eq : (box19941_19_gram110_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1)) = box19941_19_gram112_run0 := by decide +kernel

private theorem box19941_19_gram112_run : box19941_19_gram110_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1) = box19941_19_gram112_run0 :=
  box19941_19_gram112_run0_eq

def box19941_19_gram112 : Tree 12 := .close 5 0x71bab1a7a1b4b7a474b1
private theorem box19941_19_gram112_checked : box19941_19_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram110_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram112_run (by decide +kernel)

def box19941_19_gram110 : Tree 12 := .split 0 0x0 4 11 (92719166090920) box19941_19_gram111 box19941_19_gram112
private theorem box19941_19_gram110_checked : box19941_19_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram108_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram110_run box19941_19_gram110_left_eq box19941_19_gram110_right_eq box19941_19_gram111_checked box19941_19_gram112_checked

def box19941_19_gram108 : Tree 12 := .split 2 0x74bab731 3 11 (-138624396537689) box19941_19_gram109 box19941_19_gram110
private theorem box19941_19_gram108_checked : box19941_19_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram108_run box19941_19_gram108_left_eq box19941_19_gram108_right_eq box19941_19_gram109_checked box19941_19_gram110_checked

def box19941_19_gram92 : Tree 12 := .split 0 0x0 1 11 (46813935644152) box19941_19_gram93 box19941_19_gram108
theorem box19941_19_gram92_checked : box19941_19_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram92_run box19941_19_gram92_left_eq box19941_19_gram92_right_eq box19941_19_gram93_checked box19941_19_gram108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
