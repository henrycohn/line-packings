module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35051Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35051 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35051_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35051Pattern row35051Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box35051_0_start : Option (Grid 11) := box35051_0_startRows.map Grid.ofRows
private theorem box35051_0_start_eq : (some (angleStart row35051Pattern row35051Cuts (194217733930352, 194647598996347))) = box35051_0_start := by decide +kernel

private def box35051_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_start.bind (run row35051Orientation.signs 8 0x52633210213032109563615321303210))).map Grid.toRows)
private def box35051_0_gram0_run0 : Option (Grid 11) := box35051_0_gram0_run0Rows.map Grid.ofRows
private theorem box35051_0_gram0_run0_eq : (box35051_0_start.bind (run row35051Orientation.signs 8 0x52633210213032109563615321303210)) = box35051_0_gram0_run0 := by decide +kernel

private theorem box35051_0_gram0_run : box35051_0_start.bind (run row35051Orientation.signs 8 0x52633210213032109563615321303210) = box35051_0_gram0_run0 :=
  box35051_0_gram0_run0_eq

private def box35051_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram0_run0 0 0 5 9 (-100969438407248) false).map Grid.toRows)
private def box35051_0_gram0_left : Option (Grid 11) := box35051_0_gram0_leftRows.map Grid.ofRows
private theorem box35051_0_gram0_left_eq : splitChild? row35051Orientation.signs box35051_0_gram0_run0 0 0 5 9 (-100969438407248) false = box35051_0_gram0_left := by decide +kernel

private def box35051_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram0_run0 0 0 5 9 (-100969438407248) true).map Grid.toRows)
private def box35051_0_gram0_right : Option (Grid 11) := box35051_0_gram0_rightRows.map Grid.ofRows
private theorem box35051_0_gram0_right_eq : splitChild? row35051Orientation.signs box35051_0_gram0_run0 0 0 5 9 (-100969438407248) true = box35051_0_gram0_right := by decide +kernel

private theorem box35051_0_gram1_run : box35051_0_gram0_left.bind (run row35051Orientation.signs 0 0x0) = box35051_0_gram0_left :=
  run_from_zero row35051Orientation.signs 0 box35051_0_gram0_left

private def box35051_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram0_left 0 0 1 9 (87693254517667) false).map Grid.toRows)
private def box35051_0_gram1_left : Option (Grid 11) := box35051_0_gram1_leftRows.map Grid.ofRows
private theorem box35051_0_gram1_left_eq : splitChild? row35051Orientation.signs box35051_0_gram0_left 0 0 1 9 (87693254517667) false = box35051_0_gram1_left := by decide +kernel

private def box35051_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram0_left 0 0 1 9 (87693254517667) true).map Grid.toRows)
private def box35051_0_gram1_right : Option (Grid 11) := box35051_0_gram1_rightRows.map Grid.ofRows
private theorem box35051_0_gram1_right_eq : splitChild? row35051Orientation.signs box35051_0_gram0_left 0 0 1 9 (87693254517667) true = box35051_0_gram1_right := by decide +kernel

private def box35051_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram1_left.bind (run row35051Orientation.signs 1 0x8531))).map Grid.toRows)
private def box35051_0_gram2_run0 : Option (Grid 11) := box35051_0_gram2_run0Rows.map Grid.ofRows
private theorem box35051_0_gram2_run0_eq : (box35051_0_gram1_left.bind (run row35051Orientation.signs 1 0x8531)) = box35051_0_gram2_run0 := by decide +kernel

private theorem box35051_0_gram2_run : box35051_0_gram1_left.bind (run row35051Orientation.signs 1 0x8531) = box35051_0_gram2_run0 :=
  box35051_0_gram2_run0_eq

private def box35051_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram2_run0 0 0 5 9 (-147808518701798) false).map Grid.toRows)
private def box35051_0_gram2_left : Option (Grid 11) := box35051_0_gram2_leftRows.map Grid.ofRows
private theorem box35051_0_gram2_left_eq : splitChild? row35051Orientation.signs box35051_0_gram2_run0 0 0 5 9 (-147808518701798) false = box35051_0_gram2_left := by decide +kernel

private def box35051_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram2_run0 0 0 5 9 (-147808518701798) true).map Grid.toRows)
private def box35051_0_gram2_right : Option (Grid 11) := box35051_0_gram2_rightRows.map Grid.ofRows
private theorem box35051_0_gram2_right_eq : splitChild? row35051Orientation.signs box35051_0_gram2_run0 0 0 5 9 (-147808518701798) true = box35051_0_gram2_right := by decide +kernel

private def box35051_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram2_left.bind (run row35051Orientation.signs 8 0x407270626052764250425240642042a76094a263a653a453645342535490a398a983a398a98350415490a398a965))).map Grid.toRows)
private def box35051_0_gram3_run0 : Option (Grid 11) := box35051_0_gram3_run0Rows.map Grid.ofRows
private theorem box35051_0_gram3_run0_eq : (box35051_0_gram2_left.bind (run row35051Orientation.signs 8 0x407270626052764250425240642042a76094a263a653a453645342535490a398a983a398a98350415490a398a965)) = box35051_0_gram3_run0 := by decide +kernel

private def box35051_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram3_run0.bind (run row35051Orientation.signs 8 0x407270626052764250425240642042a76094a263a653a453645342535490))).map Grid.toRows)
private def box35051_0_gram3_run8 : Option (Grid 11) := box35051_0_gram3_run8Rows.map Grid.ofRows
private theorem box35051_0_gram3_run8_eq : (box35051_0_gram3_run0.bind (run row35051Orientation.signs 8 0x407270626052764250425240642042a76094a263a653a453645342535490)) = box35051_0_gram3_run8 := by decide +kernel

private def box35051_0_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram3_run8.bind (run row35051Orientation.signs 7 0x4072706260527642504252406420))).map Grid.toRows)
private def box35051_0_gram3_run16 : Option (Grid 11) := box35051_0_gram3_run16Rows.map Grid.ofRows
private theorem box35051_0_gram3_run16_eq : (box35051_0_gram3_run8.bind (run row35051Orientation.signs 7 0x4072706260527642504252406420)) = box35051_0_gram3_run16 := by decide +kernel

private theorem box35051_0_gram3_run : box35051_0_gram2_left.bind (run row35051Orientation.signs 23 0x407270626052764250425240642042a76094a263a653a453645342535490a398a983a398a98350415490a398a965) = box35051_0_gram3_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x407270626052764250425240642042a76094a263a653a453645342535490a398a983a398a98350415490a398a965 box35051_0_gram3_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x407270626052764250425240642042a76094a263a653a453645342535490 box35051_0_gram3_run8_eq (box35051_0_gram3_run16_eq))

def box35051_0_gram3 : Tree 11 := .close 23 0x407270626052764250425240642042a76094a263a653a453645342535490a398a983a398a98350415490a398a965
private theorem box35051_0_gram3_checked : box35051_0_gram3.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram3_run (by decide +kernel)

private def box35051_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593))).map Grid.toRows)
private def box35051_0_gram4_run0 : Option (Grid 11) := box35051_0_gram4_run0Rows.map Grid.ofRows
private theorem box35051_0_gram4_run0_eq : (box35051_0_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593)) = box35051_0_gram4_run0 := by decide +kernel

private theorem box35051_0_gram4_run : box35051_0_gram2_right.bind (run row35051Orientation.signs 2 0xa3988593) = box35051_0_gram4_run0 :=
  box35051_0_gram4_run0_eq

private def box35051_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram4_run0 0 0 1 9 (54656961817477) false).map Grid.toRows)
private def box35051_0_gram4_left : Option (Grid 11) := box35051_0_gram4_leftRows.map Grid.ofRows
private theorem box35051_0_gram4_left_eq : splitChild? row35051Orientation.signs box35051_0_gram4_run0 0 0 1 9 (54656961817477) false = box35051_0_gram4_left := by decide +kernel

private def box35051_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram4_run0 0 0 1 9 (54656961817477) true).map Grid.toRows)
private def box35051_0_gram4_right : Option (Grid 11) := box35051_0_gram4_rightRows.map Grid.ofRows
private theorem box35051_0_gram4_right_eq : splitChild? row35051Orientation.signs box35051_0_gram4_run0 0 0 1 9 (54656961817477) true = box35051_0_gram4_right := by decide +kernel

private def box35051_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram4_left.bind (run row35051Orientation.signs 8 0x81939083809191404031819343919140))).map Grid.toRows)
private def box35051_0_gram5_run0 : Option (Grid 11) := box35051_0_gram5_run0Rows.map Grid.ofRows
private theorem box35051_0_gram5_run0_eq : (box35051_0_gram4_left.bind (run row35051Orientation.signs 8 0x81939083809191404031819343919140)) = box35051_0_gram5_run0 := by decide +kernel

private theorem box35051_0_gram5_run : box35051_0_gram4_left.bind (run row35051Orientation.signs 8 0x81939083809191404031819343919140) = box35051_0_gram5_run0 :=
  box35051_0_gram5_run0_eq

private def box35051_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram5_run0 0 0 5 9 (-124388978554523) false).map Grid.toRows)
private def box35051_0_gram5_left : Option (Grid 11) := box35051_0_gram5_leftRows.map Grid.ofRows
private theorem box35051_0_gram5_left_eq : splitChild? row35051Orientation.signs box35051_0_gram5_run0 0 0 5 9 (-124388978554523) false = box35051_0_gram5_left := by decide +kernel

private def box35051_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram5_run0 0 0 5 9 (-124388978554523) true).map Grid.toRows)
private def box35051_0_gram5_right : Option (Grid 11) := box35051_0_gram5_rightRows.map Grid.ofRows
private theorem box35051_0_gram5_right_eq : splitChild? row35051Orientation.signs box35051_0_gram5_run0 0 0 5 9 (-124388978554523) true = box35051_0_gram5_right := by decide +kernel

private def box35051_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram5_left.bind (run row35051Orientation.signs 8 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695a9858193908385918491809191408230))).map Grid.toRows)
private def box35051_0_gram6_run0 : Option (Grid 11) := box35051_0_gram6_run0Rows.map Grid.ofRows
private theorem box35051_0_gram6_run0_eq : (box35051_0_gram5_left.bind (run row35051Orientation.signs 8 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695a9858193908385918491809191408230)) = box35051_0_gram6_run0 := by decide +kernel

private def box35051_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram6_run0.bind (run row35051Orientation.signs 8 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695))).map Grid.toRows)
private def box35051_0_gram6_run8 : Option (Grid 11) := box35051_0_gram6_run8Rows.map Grid.ofRows
private theorem box35051_0_gram6_run8_eq : (box35051_0_gram6_run0.bind (run row35051Orientation.signs 8 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695)) = box35051_0_gram6_run8 := by decide +kernel

private def box35051_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram6_run8.bind (run row35051Orientation.signs 7 0x80428291428182418290924042a7))).map Grid.toRows)
private def box35051_0_gram6_run16 : Option (Grid 11) := box35051_0_gram6_run16Rows.map Grid.ofRows
private theorem box35051_0_gram6_run16_eq : (box35051_0_gram6_run8.bind (run row35051Orientation.signs 7 0x80428291428182418290924042a7)) = box35051_0_gram6_run16 := by decide +kernel

private theorem box35051_0_gram6_run : box35051_0_gram5_left.bind (run row35051Orientation.signs 23 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695a9858193908385918491809191408230) = box35051_0_gram6_run16 :=
  run_from_eq row35051Orientation.signs 8 15 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695a9858193908385918491809191408230 box35051_0_gram6_run0_eq (run_from_eq row35051Orientation.signs 8 7 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695 box35051_0_gram6_run8_eq (box35051_0_gram6_run16_eq))

def box35051_0_gram6 : Tree 11 := .close 23 0x80428291428182418290924042a7a4939083a263a6538091a386a6958695a9858193908385918491809191408230
private theorem box35051_0_gram6_checked : box35051_0_gram6.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram6_run (by decide +kernel)

private def box35051_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram5_right.bind (run row35051Orientation.signs 8 0x32a5a2745263a4815341a4905490425032505410a386a6958695a195a98585915491509150415490))).map Grid.toRows)
private def box35051_0_gram7_run0 : Option (Grid 11) := box35051_0_gram7_run0Rows.map Grid.ofRows
private theorem box35051_0_gram7_run0_eq : (box35051_0_gram5_right.bind (run row35051Orientation.signs 8 0x32a5a2745263a4815341a4905490425032505410a386a6958695a195a98585915491509150415490)) = box35051_0_gram7_run0 := by decide +kernel

private def box35051_0_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram7_run0.bind (run row35051Orientation.signs 8 0x32a5a2745263a4815341a4905490425032505410a386a695))).map Grid.toRows)
private def box35051_0_gram7_run8 : Option (Grid 11) := box35051_0_gram7_run8Rows.map Grid.ofRows
private theorem box35051_0_gram7_run8_eq : (box35051_0_gram7_run0.bind (run row35051Orientation.signs 8 0x32a5a2745263a4815341a4905490425032505410a386a695)) = box35051_0_gram7_run8 := by decide +kernel

private def box35051_0_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram7_run8.bind (run row35051Orientation.signs 4 0x32a5a2745263a481))).map Grid.toRows)
private def box35051_0_gram7_run16 : Option (Grid 11) := box35051_0_gram7_run16Rows.map Grid.ofRows
private theorem box35051_0_gram7_run16_eq : (box35051_0_gram7_run8.bind (run row35051Orientation.signs 4 0x32a5a2745263a481)) = box35051_0_gram7_run16 := by decide +kernel

private theorem box35051_0_gram7_run : box35051_0_gram5_right.bind (run row35051Orientation.signs 20 0x32a5a2745263a4815341a4905490425032505410a386a6958695a195a98585915491509150415490) = box35051_0_gram7_run16 :=
  run_from_eq row35051Orientation.signs 8 12 0x32a5a2745263a4815341a4905490425032505410a386a6958695a195a98585915491509150415490 box35051_0_gram7_run0_eq (run_from_eq row35051Orientation.signs 8 4 0x32a5a2745263a4815341a4905490425032505410a386a695 box35051_0_gram7_run8_eq (box35051_0_gram7_run16_eq))

def box35051_0_gram7 : Tree 11 := .close 20 0x32a5a2745263a4815341a4905490425032505410a386a6958695a195a98585915491509150415490
private theorem box35051_0_gram7_checked : box35051_0_gram7.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box35051_0_gram7_run (by decide +kernel)

def box35051_0_gram5 : Tree 11 := .split 8 0x81939083809191404031819343919140 5 9 (-124388978554523) box35051_0_gram6 box35051_0_gram7
private theorem box35051_0_gram5_checked : box35051_0_gram5.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box35051_0_gram5_run box35051_0_gram5_left_eq box35051_0_gram5_right_eq box35051_0_gram6_checked box35051_0_gram7_checked

private def box35051_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram4_right.bind (run row35051Orientation.signs 4 0x4031819343919031))).map Grid.toRows)
private def box35051_0_gram8_run0 : Option (Grid 11) := box35051_0_gram8_run0Rows.map Grid.ofRows
private theorem box35051_0_gram8_run0_eq : (box35051_0_gram4_right.bind (run row35051Orientation.signs 4 0x4031819343919031)) = box35051_0_gram8_run0 := by decide +kernel

private theorem box35051_0_gram8_run : box35051_0_gram4_right.bind (run row35051Orientation.signs 4 0x4031819343919031) = box35051_0_gram8_run0 :=
  box35051_0_gram8_run0_eq

private def box35051_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram8_run0 0 0 5 9 (-124388978554523) false).map Grid.toRows)
private def box35051_0_gram8_left : Option (Grid 11) := box35051_0_gram8_leftRows.map Grid.ofRows
private theorem box35051_0_gram8_left_eq : splitChild? row35051Orientation.signs box35051_0_gram8_run0 0 0 5 9 (-124388978554523) false = box35051_0_gram8_left := by decide +kernel

private def box35051_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram8_run0 0 0 5 9 (-124388978554523) true).map Grid.toRows)
private def box35051_0_gram8_right : Option (Grid 11) := box35051_0_gram8_rightRows.map Grid.ofRows
private theorem box35051_0_gram8_right_eq : splitChild? row35051Orientation.signs box35051_0_gram8_run0 0 0 5 9 (-124388978554523) true = box35051_0_gram8_right := by decide +kernel

private def box35051_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram8_left.bind (run row35051Orientation.signs 8 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195a9856094859364534253509154815490))).map Grid.toRows)
private def box35051_0_gram9_run0 : Option (Grid 11) := box35051_0_gram9_run0Rows.map Grid.ofRows
private theorem box35051_0_gram9_run0_eq : (box35051_0_gram8_left.bind (run row35051Orientation.signs 8 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195a9856094859364534253509154815490)) = box35051_0_gram9_run0 := by decide +kernel

private def box35051_0_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram9_run0.bind (run row35051Orientation.signs 8 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195))).map Grid.toRows)
private def box35051_0_gram9_run8 : Option (Grid 11) := box35051_0_gram9_run8Rows.map Grid.ofRows
private theorem box35051_0_gram9_run8_eq : (box35051_0_gram9_run0.bind (run row35051Orientation.signs 8 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195)) = box35051_0_gram9_run8 := by decide +kernel

private def box35051_0_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram9_run8.bind (run row35051Orientation.signs 8 0x65425432329092405240642042a7a263a653a453a490a386))).map Grid.toRows)
private def box35051_0_gram9_run16 : Option (Grid 11) := box35051_0_gram9_run16Rows.map Grid.ofRows
private theorem box35051_0_gram9_run16_eq : (box35051_0_gram9_run8.bind (run row35051Orientation.signs 8 0x65425432329092405240642042a7a263a653a453a490a386)) = box35051_0_gram9_run16 := by decide +kernel

private def box35051_0_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram9_run16.bind (run row35051Orientation.signs 4 0x6542543232909240))).map Grid.toRows)
private def box35051_0_gram9_run24 : Option (Grid 11) := box35051_0_gram9_run24Rows.map Grid.ofRows
private theorem box35051_0_gram9_run24_eq : (box35051_0_gram9_run16.bind (run row35051Orientation.signs 4 0x6542543232909240)) = box35051_0_gram9_run24 := by decide +kernel

private theorem box35051_0_gram9_run : box35051_0_gram8_left.bind (run row35051Orientation.signs 28 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195a9856094859364534253509154815490) = box35051_0_gram9_run24 :=
  run_from_eq row35051Orientation.signs 8 20 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195a9856094859364534253509154815490 box35051_0_gram9_run0_eq (run_from_eq row35051Orientation.signs 8 12 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195 box35051_0_gram9_run8_eq (run_from_eq row35051Orientation.signs 8 4 0x65425432329092405240642042a7a263a653a453a490a386 box35051_0_gram9_run16_eq (box35051_0_gram9_run24_eq)))

def box35051_0_gram9 : Tree 11 := .close 28 0x65425432329092405240642042a7a263a653a453a490a386a653a091a051a386a186a69586956195a9856094859364534253509154815490
private theorem box35051_0_gram9_checked : box35051_0_gram9.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram9_run (by decide +kernel)

private def box35051_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram8_right.bind (run row35051Orientation.signs 8 0x90749762706276429240642042a7a263a49060a9a386a6958695a9858593))).map Grid.toRows)
private def box35051_0_gram10_run0 : Option (Grid 11) := box35051_0_gram10_run0Rows.map Grid.ofRows
private theorem box35051_0_gram10_run0_eq : (box35051_0_gram8_right.bind (run row35051Orientation.signs 8 0x90749762706276429240642042a7a263a49060a9a386a6958695a9858593)) = box35051_0_gram10_run0 := by decide +kernel

private def box35051_0_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram10_run0.bind (run row35051Orientation.signs 7 0x90749762706276429240642042a7))).map Grid.toRows)
private def box35051_0_gram10_run8 : Option (Grid 11) := box35051_0_gram10_run8Rows.map Grid.ofRows
private theorem box35051_0_gram10_run8_eq : (box35051_0_gram10_run0.bind (run row35051Orientation.signs 7 0x90749762706276429240642042a7)) = box35051_0_gram10_run8 := by decide +kernel

private theorem box35051_0_gram10_run : box35051_0_gram8_right.bind (run row35051Orientation.signs 15 0x90749762706276429240642042a7a263a49060a9a386a6958695a9858593) = box35051_0_gram10_run8 :=
  run_from_eq row35051Orientation.signs 8 7 0x90749762706276429240642042a7a263a49060a9a386a6958695a9858593 box35051_0_gram10_run0_eq (box35051_0_gram10_run8_eq)

def box35051_0_gram10 : Tree 11 := .close 15 0x90749762706276429240642042a7a263a49060a9a386a6958695a9858593
private theorem box35051_0_gram10_checked : box35051_0_gram10.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box35051_0_gram10_run (by decide +kernel)

def box35051_0_gram8 : Tree 11 := .split 4 0x4031819343919031 5 9 (-124388978554523) box35051_0_gram9 box35051_0_gram10
private theorem box35051_0_gram8_checked : box35051_0_gram8.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box35051_0_gram8_run box35051_0_gram8_left_eq box35051_0_gram8_right_eq box35051_0_gram9_checked box35051_0_gram10_checked

def box35051_0_gram4 : Tree 11 := .split 2 0xa3988593 1 9 (54656961817477) box35051_0_gram5 box35051_0_gram8
private theorem box35051_0_gram4_checked : box35051_0_gram4.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box35051_0_gram4_run box35051_0_gram4_left_eq box35051_0_gram4_right_eq box35051_0_gram5_checked box35051_0_gram8_checked

def box35051_0_gram2 : Tree 11 := .split 1 0x8531 5 9 (-147808518701798) box35051_0_gram3 box35051_0_gram4
private theorem box35051_0_gram2_checked : box35051_0_gram2.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box35051_0_gram2_run box35051_0_gram2_left_eq box35051_0_gram2_right_eq box35051_0_gram3_checked box35051_0_gram4_checked

private theorem box35051_0_gram11_run : box35051_0_gram1_right.bind (run row35051Orientation.signs 0 0x0) = box35051_0_gram1_right :=
  run_from_zero row35051Orientation.signs 0 box35051_0_gram1_right

private def box35051_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram1_right 0 0 5 9 (-138642583985559) false).map Grid.toRows)
private def box35051_0_gram11_left : Option (Grid 11) := box35051_0_gram11_leftRows.map Grid.ofRows
private theorem box35051_0_gram11_left_eq : splitChild? row35051Orientation.signs box35051_0_gram1_right 0 0 5 9 (-138642583985559) false = box35051_0_gram11_left := by decide +kernel

private def box35051_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram1_right 0 0 5 9 (-138642583985559) true).map Grid.toRows)
private def box35051_0_gram11_right : Option (Grid 11) := box35051_0_gram11_rightRows.map Grid.ofRows
private theorem box35051_0_gram11_right_eq : splitChild? row35051Orientation.signs box35051_0_gram1_right 0 0 5 9 (-138642583985559) true = box35051_0_gram11_right := by decide +kernel

private def box35051_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram11_left.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_0_gram12_run0 : Option (Grid 11) := box35051_0_gram12_run0Rows.map Grid.ofRows
private theorem box35051_0_gram12_run0_eq : (box35051_0_gram11_left.bind (run row35051Orientation.signs 1 0x9051)) = box35051_0_gram12_run0 := by decide +kernel

private theorem box35051_0_gram12_run : box35051_0_gram11_left.bind (run row35051Orientation.signs 1 0x9051) = box35051_0_gram12_run0 :=
  box35051_0_gram12_run0_eq

def box35051_0_gram12 : Tree 11 := .close 1 0x9051
private theorem box35051_0_gram12_checked : box35051_0_gram12.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram12_run (by decide +kernel)

private def box35051_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram11_right.bind (run row35051Orientation.signs 5 0xa653a3988695a9858593))).map Grid.toRows)
private def box35051_0_gram13_run0 : Option (Grid 11) := box35051_0_gram13_run0Rows.map Grid.ofRows
private theorem box35051_0_gram13_run0_eq : (box35051_0_gram11_right.bind (run row35051Orientation.signs 5 0xa653a3988695a9858593)) = box35051_0_gram13_run0 := by decide +kernel

private theorem box35051_0_gram13_run : box35051_0_gram11_right.bind (run row35051Orientation.signs 5 0xa653a3988695a9858593) = box35051_0_gram13_run0 :=
  box35051_0_gram13_run0_eq

private def box35051_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram13_run0 0 0 1 9 (120729547217856) false).map Grid.toRows)
private def box35051_0_gram13_left : Option (Grid 11) := box35051_0_gram13_leftRows.map Grid.ofRows
private theorem box35051_0_gram13_left_eq : splitChild? row35051Orientation.signs box35051_0_gram13_run0 0 0 1 9 (120729547217856) false = box35051_0_gram13_left := by decide +kernel

private def box35051_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram13_run0 0 0 1 9 (120729547217856) true).map Grid.toRows)
private def box35051_0_gram13_right : Option (Grid 11) := box35051_0_gram13_rightRows.map Grid.ofRows
private theorem box35051_0_gram13_right_eq : splitChild? row35051Orientation.signs box35051_0_gram13_run0 0 0 1 9 (120729547217856) true = box35051_0_gram13_right := by decide +kernel

private def box35051_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram13_left.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a49084902160609464535481543140316198819380435491439180919031))).map Grid.toRows)
private def box35051_0_gram14_run0 : Option (Grid 11) := box35051_0_gram14_run0Rows.map Grid.ofRows
private theorem box35051_0_gram14_run0_eq : (box35051_0_gram13_left.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a49084902160609464535481543140316198819380435491439180919031)) = box35051_0_gram14_run0 := by decide +kernel

private def box35051_0_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram14_run0.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a490849021606094645354815431))).map Grid.toRows)
private def box35051_0_gram14_run8 : Option (Grid 11) := box35051_0_gram14_run8Rows.map Grid.ofRows
private theorem box35051_0_gram14_run8_eq : (box35051_0_gram14_run0.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a490849021606094645354815431)) = box35051_0_gram14_run8 := by decide +kernel

private def box35051_0_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram14_run8.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a4537062))).map Grid.toRows)
private def box35051_0_gram14_run16 : Option (Grid 11) := box35051_0_gram14_run16Rows.map Grid.ofRows
private theorem box35051_0_gram14_run16_eq : (box35051_0_gram14_run8.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a4537062)) = box35051_0_gram14_run16 := by decide +kernel

private def box35051_0_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram14_run16.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a7))).map Grid.toRows)
private def box35051_0_gram14_run24 : Option (Grid 11) := box35051_0_gram14_run24Rows.map Grid.ofRows
private theorem box35051_0_gram14_run24_eq : (box35051_0_gram14_run16.bind (run row35051Orientation.signs 8 0x408787a5759270929281824075a882a7)) = box35051_0_gram14_run24 := by decide +kernel

private theorem box35051_0_gram14_run : box35051_0_gram13_left.bind (run row35051Orientation.signs 32 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a49084902160609464535481543140316198819380435491439180919031) = box35051_0_gram14_run24 :=
  run_from_eq row35051Orientation.signs 8 24 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a49084902160609464535481543140316198819380435491439180919031 box35051_0_gram14_run0_eq (run_from_eq row35051Orientation.signs 8 16 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a490849021606094645354815431 box35051_0_gram14_run8_eq (run_from_eq row35051Orientation.signs 8 8 0x408787a5759270929281824075a882a742a7a2635263974087403210a4537062 box35051_0_gram14_run16_eq (box35051_0_gram14_run24_eq)))

def box35051_0_gram14 : Tree 11 := .close 32 0x408787a5759270929281824075a882a742a7a2635263974087403210a45370625481a49084902160609464535481543140316198819380435491439180919031
private theorem box35051_0_gram14_checked : box35051_0_gram14.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram14_run (by decide +kernel)

private def box35051_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram13_right.bind (run row35051Orientation.signs 1 0x9051))).map Grid.toRows)
private def box35051_0_gram15_run0 : Option (Grid 11) := box35051_0_gram15_run0Rows.map Grid.ofRows
private theorem box35051_0_gram15_run0_eq : (box35051_0_gram13_right.bind (run row35051Orientation.signs 1 0x9051)) = box35051_0_gram15_run0 := by decide +kernel

private theorem box35051_0_gram15_run : box35051_0_gram13_right.bind (run row35051Orientation.signs 1 0x9051) = box35051_0_gram15_run0 :=
  box35051_0_gram15_run0_eq

def box35051_0_gram15 : Tree 11 := .close 1 0x9051
private theorem box35051_0_gram15_checked : box35051_0_gram15.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box35051_0_gram15_run (by decide +kernel)

def box35051_0_gram13 : Tree 11 := .split 5 0xa653a3988695a9858593 1 9 (120729547217856) box35051_0_gram14 box35051_0_gram15
private theorem box35051_0_gram13_checked : box35051_0_gram13.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box35051_0_gram13_run box35051_0_gram13_left_eq box35051_0_gram13_right_eq box35051_0_gram14_checked box35051_0_gram15_checked

def box35051_0_gram11 : Tree 11 := .split 0 0x0 5 9 (-138642583985559) box35051_0_gram12 box35051_0_gram13
private theorem box35051_0_gram11_checked : box35051_0_gram11.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box35051_0_gram11_run box35051_0_gram11_left_eq box35051_0_gram11_right_eq box35051_0_gram12_checked box35051_0_gram13_checked

def box35051_0_gram1 : Tree 11 := .split 0 0x0 1 9 (87693254517667) box35051_0_gram2 box35051_0_gram11
private theorem box35051_0_gram1_checked : box35051_0_gram1.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box35051_0_gram1_run box35051_0_gram1_left_eq box35051_0_gram1_right_eq box35051_0_gram2_checked box35051_0_gram11_checked

private def box35051_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram0_right.bind (run row35051Orientation.signs 1 0x9253))).map Grid.toRows)
private def box35051_0_gram16_run0 : Option (Grid 11) := box35051_0_gram16_run0Rows.map Grid.ofRows
private theorem box35051_0_gram16_run0_eq : (box35051_0_gram0_right.bind (run row35051Orientation.signs 1 0x9253)) = box35051_0_gram16_run0 := by decide +kernel

private theorem box35051_0_gram16_run : box35051_0_gram0_right.bind (run row35051Orientation.signs 1 0x9253) = box35051_0_gram16_run0 :=
  box35051_0_gram16_run0_eq

private def box35051_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram16_run0 0 0 1 9 (108134134056817) false).map Grid.toRows)
private def box35051_0_gram16_left : Option (Grid 11) := box35051_0_gram16_leftRows.map Grid.ofRows
private theorem box35051_0_gram16_left_eq : splitChild? row35051Orientation.signs box35051_0_gram16_run0 0 0 1 9 (108134134056817) false = box35051_0_gram16_left := by decide +kernel

private def box35051_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram16_run0 0 0 1 9 (108134134056817) true).map Grid.toRows)
private def box35051_0_gram16_right : Option (Grid 11) := box35051_0_gram16_rightRows.map Grid.ofRows
private theorem box35051_0_gram16_right_eq : splitChild? row35051Orientation.signs box35051_0_gram16_run0 0 0 1 9 (108134134056817) true = box35051_0_gram16_right := by decide +kernel

private def box35051_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram16_left.bind (run row35051Orientation.signs 2 0x43918091))).map Grid.toRows)
private def box35051_0_gram17_run0 : Option (Grid 11) := box35051_0_gram17_run0Rows.map Grid.ofRows
private theorem box35051_0_gram17_run0_eq : (box35051_0_gram16_left.bind (run row35051Orientation.signs 2 0x43918091)) = box35051_0_gram17_run0 := by decide +kernel

private theorem box35051_0_gram17_run : box35051_0_gram16_left.bind (run row35051Orientation.signs 2 0x43918091) = box35051_0_gram17_run0 :=
  box35051_0_gram17_run0_eq

private def box35051_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram17_run0 0 0 5 9 (-54130358112698) false).map Grid.toRows)
private def box35051_0_gram17_left : Option (Grid 11) := box35051_0_gram17_leftRows.map Grid.ofRows
private theorem box35051_0_gram17_left_eq : splitChild? row35051Orientation.signs box35051_0_gram17_run0 0 0 5 9 (-54130358112698) false = box35051_0_gram17_left := by decide +kernel

private def box35051_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram17_run0 0 0 5 9 (-54130358112698) true).map Grid.toRows)
private def box35051_0_gram17_right : Option (Grid 11) := box35051_0_gram17_rightRows.map Grid.ofRows
private theorem box35051_0_gram17_right_eq : splitChild? row35051Orientation.signs box35051_0_gram17_run0 0 0 5 9 (-54130358112698) true = box35051_0_gram17_right := by decide +kernel

private def box35051_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram17_left.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398a983a398a983a083a398a395a9858593))).map Grid.toRows)
private def box35051_0_gram18_run0 : Option (Grid 11) := box35051_0_gram18_run0Rows.map Grid.ofRows
private theorem box35051_0_gram18_run0_eq : (box35051_0_gram17_left.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398a983a398a983a083a398a395a9858593)) = box35051_0_gram18_run0 := by decide +kernel

private def box35051_0_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram18_run0.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398))).map Grid.toRows)
private def box35051_0_gram18_run8 : Option (Grid 11) := box35051_0_gram18_run8Rows.map Grid.ofRows
private theorem box35051_0_gram18_run8_eq : (box35051_0_gram18_run0.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398)) = box35051_0_gram18_run8 := by decide +kernel

private def box35051_0_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram18_run8.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7))).map Grid.toRows)
private def box35051_0_gram18_run16 : Option (Grid 11) := box35051_0_gram18_run16Rows.map Grid.ofRows
private theorem box35051_0_gram18_run16_eq : (box35051_0_gram18_run8.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7)) = box35051_0_gram18_run16 := by decide +kernel

private def box35051_0_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram18_run16.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296))).map Grid.toRows)
private def box35051_0_gram18_run24 : Option (Grid 11) := box35051_0_gram18_run24Rows.map Grid.ofRows
private theorem box35051_0_gram18_run24_eq : (box35051_0_gram18_run16.bind (run row35051Orientation.signs 8 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296)) = box35051_0_gram18_run24 := by decide +kernel

private def box35051_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram18_run24.bind (run row35051Orientation.signs 7 0x421042a72184a274a263a4724062))).map Grid.toRows)
private def box35051_0_gram18_run32 : Option (Grid 11) := box35051_0_gram18_run32Rows.map Grid.ofRows
private theorem box35051_0_gram18_run32_eq : (box35051_0_gram18_run24.bind (run row35051Orientation.signs 7 0x421042a72184a274a263a4724062)) = box35051_0_gram18_run32 := by decide +kernel

private theorem box35051_0_gram18_run : box35051_0_gram17_left.bind (run row35051Orientation.signs 39 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398a983a398a983a083a398a395a9858593) = box35051_0_gram18_run32 :=
  run_from_eq row35051Orientation.signs 8 31 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398a983a398a983a083a398a395a9858593 box35051_0_gram18_run0_eq (run_from_eq row35051Orientation.signs 8 23 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398 box35051_0_gram18_run8_eq (run_from_eq row35051Orientation.signs 8 15 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7 box35051_0_gram18_run16_eq (run_from_eq row35051Orientation.signs 8 7 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296 box35051_0_gram18_run24_eq (box35051_0_gram18_run32_eq))))

def box35051_0_gram18 : Tree 11 := .close 39 0x421042a72184a274a263a4724062645254324231a4902130321042a7a296529682942184924060a9a39882a742a7a296924042a7a983a263a653a490a398a983a398a983a083a398a395a9858593
private theorem box35051_0_gram18_checked : box35051_0_gram18.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram18_run (by decide +kernel)

private def box35051_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram17_right.bind (run row35051Orientation.signs 8 0x542042a7a493a983a2635263a6533250a398a395a98585935091))).map Grid.toRows)
private def box35051_0_gram19_run0 : Option (Grid 11) := box35051_0_gram19_run0Rows.map Grid.ofRows
private theorem box35051_0_gram19_run0_eq : (box35051_0_gram17_right.bind (run row35051Orientation.signs 8 0x542042a7a493a983a2635263a6533250a398a395a98585935091)) = box35051_0_gram19_run0 := by decide +kernel

private def box35051_0_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram19_run0.bind (run row35051Orientation.signs 5 0x542042a7a493a983a263))).map Grid.toRows)
private def box35051_0_gram19_run8 : Option (Grid 11) := box35051_0_gram19_run8Rows.map Grid.ofRows
private theorem box35051_0_gram19_run8_eq : (box35051_0_gram19_run0.bind (run row35051Orientation.signs 5 0x542042a7a493a983a263)) = box35051_0_gram19_run8 := by decide +kernel

private theorem box35051_0_gram19_run : box35051_0_gram17_right.bind (run row35051Orientation.signs 13 0x542042a7a493a983a2635263a6533250a398a395a98585935091) = box35051_0_gram19_run8 :=
  run_from_eq row35051Orientation.signs 8 5 0x542042a7a493a983a2635263a6533250a398a395a98585935091 box35051_0_gram19_run0_eq (box35051_0_gram19_run8_eq)

def box35051_0_gram19 : Tree 11 := .close 13 0x542042a7a493a983a2635263a6533250a398a395a98585935091
private theorem box35051_0_gram19_checked : box35051_0_gram19.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box35051_0_gram19_run (by decide +kernel)

def box35051_0_gram17 : Tree 11 := .split 2 0x43918091 5 9 (-54130358112698) box35051_0_gram18 box35051_0_gram19
private theorem box35051_0_gram17_checked : box35051_0_gram17.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box35051_0_gram17_run box35051_0_gram17_left_eq box35051_0_gram17_right_eq box35051_0_gram18_checked box35051_0_gram19_checked

private theorem box35051_0_gram20_run : box35051_0_gram16_right.bind (run row35051Orientation.signs 0 0x0) = box35051_0_gram16_right :=
  run_from_zero row35051Orientation.signs 0 box35051_0_gram16_right

private def box35051_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram16_right 0 0 5 9 (-54130358112698) false).map Grid.toRows)
private def box35051_0_gram20_left : Option (Grid 11) := box35051_0_gram20_leftRows.map Grid.ofRows
private theorem box35051_0_gram20_left_eq : splitChild? row35051Orientation.signs box35051_0_gram16_right 0 0 5 9 (-54130358112698) false = box35051_0_gram20_left := by decide +kernel

private def box35051_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram16_right 0 0 5 9 (-54130358112698) true).map Grid.toRows)
private def box35051_0_gram20_right : Option (Grid 11) := box35051_0_gram20_rightRows.map Grid.ofRows
private theorem box35051_0_gram20_right_eq : splitChild? row35051Orientation.signs box35051_0_gram16_right 0 0 5 9 (-54130358112698) true = box35051_0_gram20_right := by decide +kernel

private def box35051_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram20_left.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a490a398a983a072a263a653a398a395a98585939153))).map Grid.toRows)
private def box35051_0_gram21_run0 : Option (Grid 11) := box35051_0_gram21_run0Rows.map Grid.ofRows
private theorem box35051_0_gram21_run0_eq : (box35051_0_gram20_left.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a490a398a983a072a263a653a398a395a98585939153)) = box35051_0_gram21_run0 := by decide +kernel

private def box35051_0_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram21_run0.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a490a398a983))).map Grid.toRows)
private def box35051_0_gram21_run8 : Option (Grid 11) := box35051_0_gram21_run8Rows.map Grid.ofRows
private theorem box35051_0_gram21_run8_eq : (box35051_0_gram21_run0.bind (run row35051Orientation.signs 8 0xa39842a7a983a263a653a490a398a983)) = box35051_0_gram21_run8 := by decide +kernel

private theorem box35051_0_gram21_run : box35051_0_gram20_left.bind (run row35051Orientation.signs 16 0xa39842a7a983a263a653a490a398a983a072a263a653a398a395a98585939153) = box35051_0_gram21_run8 :=
  run_from_eq row35051Orientation.signs 8 8 0xa39842a7a983a263a653a490a398a983a072a263a653a398a395a98585939153 box35051_0_gram21_run0_eq (box35051_0_gram21_run8_eq)

private def box35051_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram21_run8 0 0 1 9 (148699713441282) false).map Grid.toRows)
private def box35051_0_gram21_left : Option (Grid 11) := box35051_0_gram21_leftRows.map Grid.ofRows
private theorem box35051_0_gram21_left_eq : splitChild? row35051Orientation.signs box35051_0_gram21_run8 0 0 1 9 (148699713441282) false = box35051_0_gram21_left := by decide +kernel

private def box35051_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35051Orientation.signs box35051_0_gram21_run8 0 0 1 9 (148699713441282) true).map Grid.toRows)
private def box35051_0_gram21_right : Option (Grid 11) := box35051_0_gram21_rightRows.map Grid.ofRows
private theorem box35051_0_gram21_right_eq : splitChild? row35051Orientation.signs box35051_0_gram21_run8 0 0 1 9 (148699713441282) true = box35051_0_gram21_right := by decide +kernel

private def box35051_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram21_left.bind (run row35051Orientation.signs 8 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a490849054938193a983a0838043a07243919031))).map Grid.toRows)
private def box35051_0_gram22_run0 : Option (Grid 11) := box35051_0_gram22_run0Rows.map Grid.ofRows
private theorem box35051_0_gram22_run0_eq : (box35051_0_gram21_left.bind (run row35051Orientation.signs 8 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a490849054938193a983a0838043a07243919031)) = box35051_0_gram22_run0 := by decide +kernel

private def box35051_0_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram22_run0.bind (run row35051Orientation.signs 8 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a4908490))).map Grid.toRows)
private def box35051_0_gram22_run8 : Option (Grid 11) := box35051_0_gram22_run8Rows.map Grid.ofRows
private theorem box35051_0_gram22_run8_eq : (box35051_0_gram22_run0.bind (run row35051Orientation.signs 8 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a4908490)) = box35051_0_gram22_run8 := by decide +kernel

private def box35051_0_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram22_run8.bind (run row35051Orientation.signs 8 0x43626452643254324281849082909240324082a742a7))).map Grid.toRows)
private def box35051_0_gram22_run16 : Option (Grid 11) := box35051_0_gram22_run16Rows.map Grid.ofRows
private theorem box35051_0_gram22_run16_eq : (box35051_0_gram22_run8.bind (run row35051Orientation.signs 8 0x43626452643254324281849082909240324082a742a7)) = box35051_0_gram22_run16 := by decide +kernel

private def box35051_0_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram22_run16.bind (run row35051Orientation.signs 3 0x436264526432))).map Grid.toRows)
private def box35051_0_gram22_run24 : Option (Grid 11) := box35051_0_gram22_run24Rows.map Grid.ofRows
private theorem box35051_0_gram22_run24_eq : (box35051_0_gram22_run16.bind (run row35051Orientation.signs 3 0x436264526432)) = box35051_0_gram22_run24 := by decide +kernel

private theorem box35051_0_gram22_run : box35051_0_gram21_left.bind (run row35051Orientation.signs 27 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a490849054938193a983a0838043a07243919031) = box35051_0_gram22_run24 :=
  run_from_eq row35051Orientation.signs 8 19 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a490849054938193a983a0838043a07243919031 box35051_0_gram22_run0_eq (run_from_eq row35051Orientation.signs 8 11 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a4908490 box35051_0_gram22_run8_eq (run_from_eq row35051Orientation.signs 8 3 0x43626452643254324281849082909240324082a742a7 box35051_0_gram22_run16_eq (box35051_0_gram22_run24_eq)))

def box35051_0_gram22 : Tree 11 := .close 27 0x43626452643254324281849082909240324082a742a7a263a6534253804343814081a490849054938193a983a0838043a07243919031
private theorem box35051_0_gram22_checked : box35051_0_gram22.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box35051_0_gram22_run (by decide +kernel)

private def box35051_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram21_right.bind (run row35051Orientation.signs 8 0x42a7a263a653a4534253543254914391))).map Grid.toRows)
private def box35051_0_gram23_run0 : Option (Grid 11) := box35051_0_gram23_run0Rows.map Grid.ofRows
private theorem box35051_0_gram23_run0_eq : (box35051_0_gram21_right.bind (run row35051Orientation.signs 8 0x42a7a263a653a4534253543254914391)) = box35051_0_gram23_run0 := by decide +kernel

private theorem box35051_0_gram23_run : box35051_0_gram21_right.bind (run row35051Orientation.signs 8 0x42a7a263a653a4534253543254914391) = box35051_0_gram23_run0 :=
  box35051_0_gram23_run0_eq

def box35051_0_gram23 : Tree 11 := .close 8 0x42a7a263a653a4534253543254914391
private theorem box35051_0_gram23_checked : box35051_0_gram23.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box35051_0_gram23_run (by decide +kernel)

def box35051_0_gram21 : Tree 11 := .split 16 0xa39842a7a983a263a653a490a398a983a072a263a653a398a395a98585939153 1 9 (148699713441282) box35051_0_gram22 box35051_0_gram23
private theorem box35051_0_gram21_checked : box35051_0_gram21.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box35051_0_gram21_run box35051_0_gram21_left_eq box35051_0_gram21_right_eq box35051_0_gram22_checked box35051_0_gram23_checked

private def box35051_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram20_right.bind (run row35051Orientation.signs 8 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a0834281a39882968695a395a98585939253))).map Grid.toRows)
private def box35051_0_gram24_run0 : Option (Grid 11) := box35051_0_gram24_run0Rows.map Grid.ofRows
private theorem box35051_0_gram24_run0_eq : (box35051_0_gram20_right.bind (run row35051Orientation.signs 8 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a0834281a39882968695a395a98585939253)) = box35051_0_gram24_run0 := by decide +kernel

private def box35051_0_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram24_run0.bind (run row35051Orientation.signs 8 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a083))).map Grid.toRows)
private def box35051_0_gram24_run8 : Option (Grid 11) := box35051_0_gram24_run8Rows.map Grid.ofRows
private theorem box35051_0_gram24_run8_eq : (box35051_0_gram24_run0.bind (run row35051Orientation.signs 8 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a083)) = box35051_0_gram24_run8 := by decide +kernel

private def box35051_0_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35051_0_gram24_run8.bind (run row35051Orientation.signs 8 0x928182419240214042a7a29691a5a193))).map Grid.toRows)
private def box35051_0_gram24_run16 : Option (Grid 11) := box35051_0_gram24_run16Rows.map Grid.ofRows
private theorem box35051_0_gram24_run16_eq : (box35051_0_gram24_run8.bind (run row35051Orientation.signs 8 0x928182419240214042a7a29691a5a193)) = box35051_0_gram24_run16 := by decide +kernel

private theorem box35051_0_gram24_run : box35051_0_gram20_right.bind (run row35051Orientation.signs 24 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a0834281a39882968695a395a98585939253) = box35051_0_gram24_run16 :=
  run_from_eq row35051Orientation.signs 8 16 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a0834281a39882968695a395a98585939253 box35051_0_gram24_run0_eq (run_from_eq row35051Orientation.signs 8 8 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a083 box35051_0_gram24_run8_eq (box35051_0_gram24_run16_eq))

def box35051_0_gram24 : Tree 11 := .close 24 0x928182419240214042a7a29691a5a1938193a6539153a49053a9a398a983a0834281a39882968695a395a98585939253
private theorem box35051_0_gram24_checked : box35051_0_gram24.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box35051_0_gram24_run (by decide +kernel)

def box35051_0_gram20 : Tree 11 := .split 0 0x0 5 9 (-54130358112698) box35051_0_gram21 box35051_0_gram24
private theorem box35051_0_gram20_checked : box35051_0_gram20.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box35051_0_gram20_run box35051_0_gram20_left_eq box35051_0_gram20_right_eq box35051_0_gram21_checked box35051_0_gram24_checked

def box35051_0_gram16 : Tree 11 := .split 1 0x9253 1 9 (108134134056817) box35051_0_gram17 box35051_0_gram20
private theorem box35051_0_gram16_checked : box35051_0_gram16.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box35051_0_gram16_run box35051_0_gram16_left_eq box35051_0_gram16_right_eq box35051_0_gram17_checked box35051_0_gram20_checked

def box35051_0_gram0 : Tree 11 := .split 8 0x52633210213032109563615321303210 5 9 (-100969438407248) box35051_0_gram1 box35051_0_gram16
private theorem box35051_0_gram0_checked : box35051_0_gram0.checkToFrom row35051Orientation.signs (fun _ => false) box35051_0_start = true :=
  Tree.checkToFrom_split_eq box35051_0_gram0_run box35051_0_gram0_left_eq box35051_0_gram0_right_eq box35051_0_gram1_checked box35051_0_gram16_checked

def box35051_0 : CoherenceTree 11 := .box box35051_0_gram0

theorem box35051_0_checked : box35051_0.withAngles row35051Pattern row35051Orientation.signs row35051Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35051Pattern) (s := row35051Orientation.signs) (cuts := row35051Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box35051_0_gram0)
    box35051_0_start_eq box35051_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
