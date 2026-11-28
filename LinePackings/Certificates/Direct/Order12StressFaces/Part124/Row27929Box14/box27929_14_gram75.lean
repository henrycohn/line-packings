module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27929_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram35_right.bind (run row27929Orientation.signs 4 0x7092b38797838073))).map Grid.toRows)
private def box27929_14_gram75_run0 : Option (Grid 12) := box27929_14_gram75_run0Rows.map Grid.ofRows
private theorem box27929_14_gram75_run0_eq : (box27929_14_gram35_right.bind (run row27929Orientation.signs 4 0x7092b38797838073)) = box27929_14_gram75_run0 := by decide +kernel

private theorem box27929_14_gram75_run : box27929_14_gram35_right.bind (run row27929Orientation.signs 4 0x7092b38797838073) = box27929_14_gram75_run0 :=
  box27929_14_gram75_run0_eq

private def box27929_14_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram75_run0 0 0 0 7 (132533325652272) false).map Grid.toRows)
private def box27929_14_gram75_left : Option (Grid 12) := box27929_14_gram75_leftRows.map Grid.ofRows
private theorem box27929_14_gram75_left_eq : splitChild? row27929Orientation.signs box27929_14_gram75_run0 0 0 0 7 (132533325652272) false = box27929_14_gram75_left := by decide +kernel

private def box27929_14_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram75_run0 0 0 0 7 (132533325652272) true).map Grid.toRows)
private def box27929_14_gram75_right : Option (Grid 12) := box27929_14_gram75_rightRows.map Grid.ofRows
private theorem box27929_14_gram75_right_eq : splitChild? row27929Orientation.signs box27929_14_gram75_run0 0 0 0 7 (132533325652272) true = box27929_14_gram75_right := by decide +kernel

private theorem box27929_14_gram76_run : box27929_14_gram75_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram75_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram75_left

private def box27929_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram75_left 0 0 3 7 (99733248854096) false).map Grid.toRows)
private def box27929_14_gram76_left : Option (Grid 12) := box27929_14_gram76_leftRows.map Grid.ofRows
private theorem box27929_14_gram76_left_eq : splitChild? row27929Orientation.signs box27929_14_gram75_left 0 0 3 7 (99733248854096) false = box27929_14_gram76_left := by decide +kernel

private def box27929_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram75_left 0 0 3 7 (99733248854096) true).map Grid.toRows)
private def box27929_14_gram76_right : Option (Grid 12) := box27929_14_gram76_rightRows.map Grid.ofRows
private theorem box27929_14_gram76_right_eq : splitChild? row27929Orientation.signs box27929_14_gram75_left 0 0 3 7 (99733248854096) true = box27929_14_gram76_right := by decide +kernel

private theorem box27929_14_gram77_run : box27929_14_gram76_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram76_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram76_left

private def box27929_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram76_left 0 0 3 7 (88736687974562) false).map Grid.toRows)
private def box27929_14_gram77_left : Option (Grid 12) := box27929_14_gram77_leftRows.map Grid.ofRows
private theorem box27929_14_gram77_left_eq : splitChild? row27929Orientation.signs box27929_14_gram76_left 0 0 3 7 (88736687974562) false = box27929_14_gram77_left := by decide +kernel

private def box27929_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram76_left 0 0 3 7 (88736687974562) true).map Grid.toRows)
private def box27929_14_gram77_right : Option (Grid 12) := box27929_14_gram77_rightRows.map Grid.ofRows
private theorem box27929_14_gram77_right_eq : splitChild? row27929Orientation.signs box27929_14_gram76_left 0 0 3 7 (88736687974562) true = box27929_14_gram77_right := by decide +kernel

private def box27929_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram77_left.bind (run row27929Orientation.signs 5 0x70937092907297839073))).map Grid.toRows)
private def box27929_14_gram78_run0 : Option (Grid 12) := box27929_14_gram78_run0Rows.map Grid.ofRows
private theorem box27929_14_gram78_run0_eq : (box27929_14_gram77_left.bind (run row27929Orientation.signs 5 0x70937092907297839073)) = box27929_14_gram78_run0 := by decide +kernel

private theorem box27929_14_gram78_run : box27929_14_gram77_left.bind (run row27929Orientation.signs 5 0x70937092907297839073) = box27929_14_gram78_run0 :=
  box27929_14_gram78_run0_eq

def box27929_14_gram78 : Tree 12 := .close 5 0x70937092907297839073
private theorem box27929_14_gram78_checked : box27929_14_gram78.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram78_run (by decide +kernel)

private def box27929_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram77_right.bind (run row27929Orientation.signs 5 0x90737092907297839073))).map Grid.toRows)
private def box27929_14_gram79_run0 : Option (Grid 12) := box27929_14_gram79_run0Rows.map Grid.ofRows
private theorem box27929_14_gram79_run0_eq : (box27929_14_gram77_right.bind (run row27929Orientation.signs 5 0x90737092907297839073)) = box27929_14_gram79_run0 := by decide +kernel

private theorem box27929_14_gram79_run : box27929_14_gram77_right.bind (run row27929Orientation.signs 5 0x90737092907297839073) = box27929_14_gram79_run0 :=
  box27929_14_gram79_run0_eq

def box27929_14_gram79 : Tree 12 := .close 5 0x90737092907297839073
private theorem box27929_14_gram79_checked : box27929_14_gram79.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram79_run (by decide +kernel)

def box27929_14_gram77 : Tree 12 := .split 0 0x0 3 7 (88736687974562) box27929_14_gram78 box27929_14_gram79
private theorem box27929_14_gram77_checked : box27929_14_gram77.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram77_run box27929_14_gram77_left_eq box27929_14_gram77_right_eq box27929_14_gram78_checked box27929_14_gram79_checked

private def box27929_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram76_right.bind (run row27929Orientation.signs 32 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b470947092708270327081307130b0874087617575b38093709390738073709290729162a062a281762153216021927021303297b38752b39783827361739073765332707130))).map Grid.toRows)
private def box27929_14_gram80_run0 : Option (Grid 12) := box27929_14_gram80_run0Rows.map Grid.ofRows
private theorem box27929_14_gram80_run0_eq : (box27929_14_gram76_right.bind (run row27929Orientation.signs 32 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b470947092708270327081307130b0874087617575b38093709390738073709290729162a062a281762153216021927021303297b38752b39783827361739073765332707130)) = box27929_14_gram80_run0 := by decide +kernel

private def box27929_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram80_run0.bind (run row27929Orientation.signs 32 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b47094709270))).map Grid.toRows)
private def box27929_14_gram80_run32 : Option (Grid 12) := box27929_14_gram80_run32Rows.map Grid.ofRows
private theorem box27929_14_gram80_run32_eq : (box27929_14_gram80_run0.bind (run row27929Orientation.signs 32 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b47094709270)) = box27929_14_gram80_run32 := by decide +kernel

private def box27929_14_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram80_run32.bind (run row27929Orientation.signs 26 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a08140819031))).map Grid.toRows)
private def box27929_14_gram80_run64 : Option (Grid 12) := box27929_14_gram80_run64Rows.map Grid.ofRows
private theorem box27929_14_gram80_run64_eq : (box27929_14_gram80_run32.bind (run row27929Orientation.signs 26 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a08140819031)) = box27929_14_gram80_run64 := by decide +kernel

private theorem box27929_14_gram80_run : box27929_14_gram76_right.bind (run row27929Orientation.signs 90 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b470947092708270327081307130b0874087617575b38093709390738073709290729162a062a281762153216021927021303297b38752b39783827361739073765332707130) = box27929_14_gram80_run64 :=
  run_from_eq row27929Orientation.signs 32 58 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b470947092708270327081307130b0874087617575b38093709390738073709290729162a062a281762153216021927021303297b38752b39783827361739073765332707130 box27929_14_gram80_run0_eq (run_from_eq row27929Orientation.signs 32 26 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b47094709270 box27929_14_gram80_run32_eq (box27929_14_gram80_run64_eq))

def box27929_14_gram80 : Tree 12 := .close 90 0x90a490848093a062a2814081903194a084a0a8909480a0b560b5a184ba74a76481938093b6736092a162a0629132a0814081903176212180b4708270913064a984b763975097b087a796a596a296a184829381938093928395739073b65361926092913295717621948091802180b470947092708270327081307130b0874087617575b38093709390738073709290729162a062a281762153216021927021303297b38752b39783827361739073765332707130
private theorem box27929_14_gram80_checked : box27929_14_gram80.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram76_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram80_run (by decide +kernel)

def box27929_14_gram76 : Tree 12 := .split 0 0x0 3 7 (99733248854096) box27929_14_gram77 box27929_14_gram80
private theorem box27929_14_gram76_checked : box27929_14_gram76.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram75_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram76_run box27929_14_gram76_left_eq box27929_14_gram76_right_eq box27929_14_gram77_checked box27929_14_gram80_checked

private def box27929_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram75_right.bind (run row27929Orientation.signs 6 0x708380737380809390728071))).map Grid.toRows)
private def box27929_14_gram81_run0 : Option (Grid 12) := box27929_14_gram81_run0Rows.map Grid.ofRows
private theorem box27929_14_gram81_run0_eq : (box27929_14_gram75_right.bind (run row27929Orientation.signs 6 0x708380737380809390728071)) = box27929_14_gram81_run0 := by decide +kernel

private theorem box27929_14_gram81_run : box27929_14_gram75_right.bind (run row27929Orientation.signs 6 0x708380737380809390728071) = box27929_14_gram81_run0 :=
  box27929_14_gram81_run0_eq

def box27929_14_gram81 : Tree 12 := .close 6 0x708380737380809390728071
private theorem box27929_14_gram81_checked : box27929_14_gram81.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram75_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram81_run (by decide +kernel)

def box27929_14_gram75 : Tree 12 := .split 4 0x7092b38797838073 0 7 (132533325652272) box27929_14_gram76 box27929_14_gram81
theorem box27929_14_gram75_checked : box27929_14_gram75.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram75_run box27929_14_gram75_left_eq box27929_14_gram75_right_eq box27929_14_gram76_checked box27929_14_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
