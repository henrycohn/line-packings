module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box11.Bounds

/-! # Gram checks for row 27679 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram235_right.bind (run row27679Orientation.signs 5 0x91405493914390434031))).map Grid.toRows)
private def box27679_11_gram257_run0 : Option (Grid 12) := box27679_11_gram257_run0Rows.map Grid.ofRows
private theorem box27679_11_gram257_run0_eq : (box27679_11_gram235_right.bind (run row27679Orientation.signs 5 0x91405493914390434031)) = box27679_11_gram257_run0 := by decide +kernel

private theorem box27679_11_gram257_run : box27679_11_gram235_right.bind (run row27679Orientation.signs 5 0x91405493914390434031) = box27679_11_gram257_run0 :=
  box27679_11_gram257_run0_eq

private def box27679_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram257_run0 0 0 1 7 (-43655630713225) false).map Grid.toRows)
private def box27679_11_gram257_left : Option (Grid 12) := box27679_11_gram257_leftRows.map Grid.ofRows
private theorem box27679_11_gram257_left_eq : splitChild? row27679Orientation.signs box27679_11_gram257_run0 0 0 1 7 (-43655630713225) false = box27679_11_gram257_left := by decide +kernel

private def box27679_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram257_run0 0 0 1 7 (-43655630713225) true).map Grid.toRows)
private def box27679_11_gram257_right : Option (Grid 12) := box27679_11_gram257_rightRows.map Grid.ofRows
private theorem box27679_11_gram257_right_eq : splitChild? row27679Orientation.signs box27679_11_gram257_run0 0 0 1 7 (-43655630713225) true = box27679_11_gram257_right := by decide +kernel

private def box27679_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram257_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_11_gram258_run0 : Option (Grid 12) := box27679_11_gram258_run0Rows.map Grid.ofRows
private theorem box27679_11_gram258_run0_eq : (box27679_11_gram257_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_11_gram258_run0 := by decide +kernel

private theorem box27679_11_gram258_run : box27679_11_gram257_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_11_gram258_run0 :=
  box27679_11_gram258_run0_eq

private def box27679_11_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram258_run0 0 0 3 4 (156003550849997) false).map Grid.toRows)
private def box27679_11_gram258_left : Option (Grid 12) := box27679_11_gram258_leftRows.map Grid.ofRows
private theorem box27679_11_gram258_left_eq : splitChild? row27679Orientation.signs box27679_11_gram258_run0 0 0 3 4 (156003550849997) false = box27679_11_gram258_left := by decide +kernel

private def box27679_11_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram258_run0 0 0 3 4 (156003550849997) true).map Grid.toRows)
private def box27679_11_gram258_right : Option (Grid 12) := box27679_11_gram258_rightRows.map Grid.ofRows
private theorem box27679_11_gram258_right_eq : splitChild? row27679Orientation.signs box27679_11_gram258_run0 0 0 3 4 (156003550849997) true = box27679_11_gram258_right := by decide +kernel

private def box27679_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram258_left.bind (run row27679Orientation.signs 19 0xa187a8b7b7812130a174a4903270a087b184a074b19381937653984391439043804370414031))).map Grid.toRows)
private def box27679_11_gram259_run0 : Option (Grid 12) := box27679_11_gram259_run0Rows.map Grid.ofRows
private theorem box27679_11_gram259_run0_eq : (box27679_11_gram258_left.bind (run row27679Orientation.signs 19 0xa187a8b7b7812130a174a4903270a087b184a074b19381937653984391439043804370414031)) = box27679_11_gram259_run0 := by decide +kernel

private theorem box27679_11_gram259_run : box27679_11_gram258_left.bind (run row27679Orientation.signs 19 0xa187a8b7b7812130a174a4903270a087b184a074b19381937653984391439043804370414031) = box27679_11_gram259_run0 :=
  box27679_11_gram259_run0_eq

private def box27679_11_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram259_run0 0 0 1 7 (-52735460867288) false).map Grid.toRows)
private def box27679_11_gram259_left : Option (Grid 12) := box27679_11_gram259_leftRows.map Grid.ofRows
private theorem box27679_11_gram259_left_eq : splitChild? row27679Orientation.signs box27679_11_gram259_run0 0 0 1 7 (-52735460867288) false = box27679_11_gram259_left := by decide +kernel

private def box27679_11_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram259_run0 0 0 1 7 (-52735460867288) true).map Grid.toRows)
private def box27679_11_gram259_right : Option (Grid 12) := box27679_11_gram259_rightRows.map Grid.ofRows
private theorem box27679_11_gram259_right_eq : splitChild? row27679Orientation.signs box27679_11_gram259_run0 0 0 1 7 (-52735460867288) true = box27679_11_gram259_right := by decide +kernel

private def box27679_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram259_left.bind (run row27679Orientation.signs 20 0x84a7a187a087b084a871a174a4715341a490a397a097a087b0838673807395715471974173417041))).map Grid.toRows)
private def box27679_11_gram260_run0 : Option (Grid 12) := box27679_11_gram260_run0Rows.map Grid.ofRows
private theorem box27679_11_gram260_run0_eq : (box27679_11_gram259_left.bind (run row27679Orientation.signs 20 0x84a7a187a087b084a871a174a4715341a490a397a097a087b0838673807395715471974173417041)) = box27679_11_gram260_run0 := by decide +kernel

private theorem box27679_11_gram260_run : box27679_11_gram259_left.bind (run row27679Orientation.signs 20 0x84a7a187a087b084a871a174a4715341a490a397a097a087b0838673807395715471974173417041) = box27679_11_gram260_run0 :=
  box27679_11_gram260_run0_eq

private def box27679_11_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram260_run0 0 0 3 4 (151142998268778) false).map Grid.toRows)
private def box27679_11_gram260_left : Option (Grid 12) := box27679_11_gram260_leftRows.map Grid.ofRows
private theorem box27679_11_gram260_left_eq : splitChild? row27679Orientation.signs box27679_11_gram260_run0 0 0 3 4 (151142998268778) false = box27679_11_gram260_left := by decide +kernel

private def box27679_11_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram260_run0 0 0 3 4 (151142998268778) true).map Grid.toRows)
private def box27679_11_gram260_right : Option (Grid 12) := box27679_11_gram260_rightRows.map Grid.ofRows
private theorem box27679_11_gram260_right_eq : splitChild? row27679Orientation.signs box27679_11_gram260_run0 0 0 3 4 (151142998268778) true = box27679_11_gram260_right := by decide +kernel

private def box27679_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram260_left.bind (run row27679Orientation.signs 32 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471b490a49084a7a097a395b184b084a17475a381939873617375637632a091a9719571a4719741b490a4903270a397a387a087b193807391439043734170414031))).map Grid.toRows)
private def box27679_11_gram261_run0 : Option (Grid 12) := box27679_11_gram261_run0Rows.map Grid.ofRows
private theorem box27679_11_gram261_run0_eq : (box27679_11_gram260_left.bind (run row27679Orientation.signs 32 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471b490a49084a7a097a395b184b084a17475a381939873617375637632a091a9719571a4719741b490a4903270a397a387a087b193807391439043734170414031)) = box27679_11_gram261_run0 := by decide +kernel

private def box27679_11_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram261_run0.bind (run row27679Orientation.signs 32 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471))).map Grid.toRows)
private def box27679_11_gram261_run32 : Option (Grid 12) := box27679_11_gram261_run32Rows.map Grid.ofRows
private theorem box27679_11_gram261_run32_eq : (box27679_11_gram261_run0.bind (run row27679Orientation.signs 32 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471)) = box27679_11_gram261_run32 := by decide +kernel

private def box27679_11_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram261_run32.bind (run row27679Orientation.signs 20 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a6736072))).map Grid.toRows)
private def box27679_11_gram261_run64 : Option (Grid 12) := box27679_11_gram261_run64Rows.map Grid.ofRows
private theorem box27679_11_gram261_run64_eq : (box27679_11_gram261_run32.bind (run row27679Orientation.signs 20 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a6736072)) = box27679_11_gram261_run64 := by decide +kernel

private theorem box27679_11_gram261_run : box27679_11_gram260_left.bind (run row27679Orientation.signs 84 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471b490a49084a7a097a395b184b084a17475a381939873617375637632a091a9719571a4719741b490a4903270a397a387a087b193807391439043734170414031) = box27679_11_gram261_run64 :=
  run_from_eq row27679Orientation.signs 32 52 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471b490a49084a7a097a395b184b084a17475a381939873617375637632a091a9719571a4719741b490a4903270a397a387a087b193807391439043734170414031 box27679_11_gram261_run0_eq (run_from_eq row27679Orientation.signs 32 20 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471 box27679_11_gram261_run32_eq (box27679_11_gram261_run64_eq))

def box27679_11_gram261 : Tree 12 := .close 84 0x10636072768161a586b4b684a6736431b4906490762060b9b09661a5a365b684b084b064a673607286716431b490649060b961a5a36586b4b084b06476536072647153416431b49075a3a6737653b6715471534184a761a5a395b08475a3a673b781a97195715471b490a49084a7a097a395b184b084a17475a381939873617375637632a091a9719571a4719741b490a4903270a397a387a087b193807391439043734170414031
private theorem box27679_11_gram261_checked : box27679_11_gram261.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram260_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram261_run (by decide +kernel)

private def box27679_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram260_right.bind (run row27679Orientation.signs 32 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5a365a165b08475a3a673617375637632a4719741a341b490a490327084a7a087a395b084a174a074b193807391439043a971a4717341534170414031b490a490))).map Grid.toRows)
private def box27679_11_gram262_run0 : Option (Grid 12) := box27679_11_gram262_run0Rows.map Grid.ofRows
private theorem box27679_11_gram262_run0_eq : (box27679_11_gram260_right.bind (run row27679Orientation.signs 32 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5a365a165b08475a3a673617375637632a4719741a341b490a490327084a7a087a395b084a174a074b193807391439043a971a4717341534170414031b490a490)) = box27679_11_gram262_run0 := by decide +kernel

private def box27679_11_gram262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram262_run0.bind (run row27679Orientation.signs 32 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5))).map Grid.toRows)
private def box27679_11_gram262_run32 : Option (Grid 12) := box27679_11_gram262_run32Rows.map Grid.ofRows
private theorem box27679_11_gram262_run32_eq : (box27679_11_gram262_run0.bind (run row27679Orientation.signs 32 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5)) = box27679_11_gram262_run32 := by decide +kernel

private def box27679_11_gram262_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram262_run32.bind (run row27679Orientation.signs 10 0x706276b1b781b14060b9b09661a5b084a6736072))).map Grid.toRows)
private def box27679_11_gram262_run64 : Option (Grid 12) := box27679_11_gram262_run64Rows.map Grid.ofRows
private theorem box27679_11_gram262_run64_eq : (box27679_11_gram262_run32.bind (run row27679Orientation.signs 10 0x706276b1b781b14060b9b09661a5b084a6736072)) = box27679_11_gram262_run64 := by decide +kernel

private theorem box27679_11_gram262_run : box27679_11_gram260_right.bind (run row27679Orientation.signs 74 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5a365a165b08475a3a673617375637632a4719741a341b490a490327084a7a087a395b084a174a074b193807391439043a971a4717341534170414031b490a490) = box27679_11_gram262_run64 :=
  run_from_eq row27679Orientation.signs 32 42 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5a365a165b08475a3a673617375637632a4719741a341b490a490327084a7a087a395b084a174a074b193807391439043a971a4717341534170414031b490a490 box27679_11_gram262_run0_eq (run_from_eq row27679Orientation.signs 32 10 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5 box27679_11_gram262_run32_eq (box27679_11_gram262_run64_eq))

def box27679_11_gram262 : Tree 12 := .close 74 0x706276b1b781b14060b9b09661a5b084a67360726371b490762060b961a5a365b084b064a67376536072b671a34153416431b49084a761a5a365b08475a3a6737653a47164715471a341b490a49084a7a09761a5a365a165b08475a3a673617375637632a4719741a341b490a490327084a7a087a395b084a174a074b193807391439043a971a4717341534170414031b490a490
private theorem box27679_11_gram262_checked : box27679_11_gram262.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram260_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram262_run (by decide +kernel)

def box27679_11_gram260 : Tree 12 := .split 20 0x84a7a187a087b084a871a174a4715341a490a397a097a087b0838673807395715471974173417041 3 4 (151142998268778) box27679_11_gram261 box27679_11_gram262
private theorem box27679_11_gram260_checked : box27679_11_gram260.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram259_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram260_run box27679_11_gram260_left_eq box27679_11_gram260_right_eq box27679_11_gram261_checked box27679_11_gram262_checked

private def box27679_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram259_right.bind (run row27679Orientation.signs 32 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b4902130321084a761a5b084a17475a3a67321737632a471a3415341b490a49032702130321084a7a397a097a187a087a8b4b084b08321738073a47154719741734170417031))).map Grid.toRows)
private def box27679_11_gram263_run0 : Option (Grid 12) := box27679_11_gram263_run0Rows.map Grid.ofRows
private theorem box27679_11_gram263_run0_eq : (box27679_11_gram259_right.bind (run row27679Orientation.signs 32 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b4902130321084a761a5b084a17475a3a67321737632a471a3415341b490a49032702130321084a7a397a097a187a087a8b4b084b08321738073a47154719741734170417031)) = box27679_11_gram263_run0 := by decide +kernel

private def box27679_11_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram263_run0.bind (run row27679Orientation.signs 32 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b49021303210))).map Grid.toRows)
private def box27679_11_gram263_run32 : Option (Grid 12) := box27679_11_gram263_run32Rows.map Grid.ofRows
private theorem box27679_11_gram263_run32_eq : (box27679_11_gram263_run0.bind (run row27679Orientation.signs 32 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b49021303210)) = box27679_11_gram263_run32 := by decide +kernel

private def box27679_11_gram263_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram263_run32.bind (run row27679Orientation.signs 1 0x7062))).map Grid.toRows)
private def box27679_11_gram263_run64 : Option (Grid 12) := box27679_11_gram263_run64Rows.map Grid.ofRows
private theorem box27679_11_gram263_run64_eq : (box27679_11_gram263_run32.bind (run row27679Orientation.signs 1 0x7062)) = box27679_11_gram263_run64 := by decide +kernel

private theorem box27679_11_gram263_run : box27679_11_gram259_right.bind (run row27679Orientation.signs 65 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b4902130321084a761a5b084a17475a3a67321737632a471a3415341b490a49032702130321084a7a397a097a187a087a8b4b084b08321738073a47154719741734170417031) = box27679_11_gram263_run64 :=
  run_from_eq row27679Orientation.signs 32 33 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b4902130321084a761a5b084a17475a3a67321737632a471a3415341b490a49032702130321084a7a397a097a187a087a8b4b084b08321738073a47154719741734170417031 box27679_11_gram263_run0_eq (run_from_eq row27679Orientation.signs 32 1 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b49021303210 box27679_11_gram263_run32_eq (box27679_11_gram263_run64_eq))

def box27679_11_gram263 : Tree 12 := .close 65 0x706276b1b7816031b140613060b9b09661a5b084b064a673607276326371a3416431b490321060b961a5b084a6736173217376537632b671a471a341b4902130321084a761a5b084a17475a3a67321737632a471a3415341b490a49032702130321084a7a397a097a187a087a8b4b084b08321738073a47154719741734170417031
private theorem box27679_11_gram263_checked : box27679_11_gram263.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram259_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram263_run (by decide +kernel)

def box27679_11_gram259 : Tree 12 := .split 19 0xa187a8b7b7812130a174a4903270a087b184a074b19381937653984391439043804370414031 1 7 (-52735460867288) box27679_11_gram260 box27679_11_gram263
private theorem box27679_11_gram259_checked : box27679_11_gram259.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram258_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram259_run box27679_11_gram259_left_eq box27679_11_gram259_right_eq box27679_11_gram260_checked box27679_11_gram263_checked

private def box27679_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram258_right.bind (run row27679Orientation.signs 30 0xa17475a3a3415341a490a187a087a174a074a4715471a4902130a8b7a187a087a174b78132707031b184a07481939843914390438043734170414031))).map Grid.toRows)
private def box27679_11_gram264_run0 : Option (Grid 12) := box27679_11_gram264_run0Rows.map Grid.ofRows
private theorem box27679_11_gram264_run0_eq : (box27679_11_gram258_right.bind (run row27679Orientation.signs 30 0xa17475a3a3415341a490a187a087a174a074a4715471a4902130a8b7a187a087a174b78132707031b184a07481939843914390438043734170414031)) = box27679_11_gram264_run0 := by decide +kernel

private theorem box27679_11_gram264_run : box27679_11_gram258_right.bind (run row27679Orientation.signs 30 0xa17475a3a3415341a490a187a087a174a074a4715471a4902130a8b7a187a087a174b78132707031b184a07481939843914390438043734170414031) = box27679_11_gram264_run0 :=
  box27679_11_gram264_run0_eq

private def box27679_11_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram264_run0 0 0 1 7 (-52735460867288) false).map Grid.toRows)
private def box27679_11_gram264_left : Option (Grid 12) := box27679_11_gram264_leftRows.map Grid.ofRows
private theorem box27679_11_gram264_left_eq : splitChild? row27679Orientation.signs box27679_11_gram264_run0 0 0 1 7 (-52735460867288) false = box27679_11_gram264_left := by decide +kernel

private def box27679_11_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_11_gram264_run0 0 0 1 7 (-52735460867288) true).map Grid.toRows)
private def box27679_11_gram264_right : Option (Grid 12) := box27679_11_gram264_rightRows.map Grid.ofRows
private theorem box27679_11_gram264_right_eq : splitChild? row27679Orientation.signs box27679_11_gram264_run0 0 0 1 7 (-52735460867288) true = box27679_11_gram264_right := by decide +kernel

private def box27679_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram264_left.bind (run row27679Orientation.signs 32 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471a3415341327021303210a365a16575a3a6736173217375637632a4715471a34153417031327021303210a397a18775a32173a871a47154719741734170419731))).map Grid.toRows)
private def box27679_11_gram265_run0 : Option (Grid 12) := box27679_11_gram265_run0Rows.map Grid.ofRows
private theorem box27679_11_gram265_run0_eq : (box27679_11_gram264_left.bind (run row27679Orientation.signs 32 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471a3415341327021303210a365a16575a3a6736173217375637632a4715471a34153417031327021303210a397a18775a32173a871a47154719741734170419731)) = box27679_11_gram265_run0 := by decide +kernel

private def box27679_11_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram265_run0.bind (run row27679Orientation.signs 22 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471))).map Grid.toRows)
private def box27679_11_gram265_run32 : Option (Grid 12) := box27679_11_gram265_run32Rows.map Grid.ofRows
private theorem box27679_11_gram265_run32_eq : (box27679_11_gram265_run0.bind (run row27679Orientation.signs 22 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471)) = box27679_11_gram265_run32 := by decide +kernel

private theorem box27679_11_gram265_run : box27679_11_gram264_left.bind (run row27679Orientation.signs 54 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471a3415341327021303210a365a16575a3a6736173217375637632a4715471a34153417031327021303210a397a18775a32173a871a47154719741734170419731) = box27679_11_gram265_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471a3415341327021303210a365a16575a3a6736173217375637632a4715471a34153417031327021303210a397a18775a32173a871a47154719741734170419731 box27679_11_gram265_run0_eq (box27679_11_gram265_run32_eq)

def box27679_11_gram265 : Tree 12 := .close 54 0x1063607260b961a5a67376537632b6716371a3415341321061a5a365a165b08475a3a67321737632a4715471a3415341327021303210a365a16575a3a6736173217375637632a4715471a34153417031327021303210a397a18775a32173a871a47154719741734170419731
private theorem box27679_11_gram265_checked : box27679_11_gram265.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram264_left = true :=
  Tree.checkToFrom_close_eq box27679_11_gram265_run (by decide +kernel)

private def box27679_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram264_right.bind (run row27679Orientation.signs 13 0xa165a67361737632a3413210a397a187a1742173a87197417341))).map Grid.toRows)
private def box27679_11_gram266_run0 : Option (Grid 12) := box27679_11_gram266_run0Rows.map Grid.ofRows
private theorem box27679_11_gram266_run0_eq : (box27679_11_gram264_right.bind (run row27679Orientation.signs 13 0xa165a67361737632a3413210a397a187a1742173a87197417341)) = box27679_11_gram266_run0 := by decide +kernel

private theorem box27679_11_gram266_run : box27679_11_gram264_right.bind (run row27679Orientation.signs 13 0xa165a67361737632a3413210a397a187a1742173a87197417341) = box27679_11_gram266_run0 :=
  box27679_11_gram266_run0_eq

def box27679_11_gram266 : Tree 12 := .close 13 0xa165a67361737632a3413210a397a187a1742173a87197417341
private theorem box27679_11_gram266_checked : box27679_11_gram266.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram264_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram266_run (by decide +kernel)

def box27679_11_gram264 : Tree 12 := .split 30 0xa17475a3a3415341a490a187a087a174a074a4715471a4902130a8b7a187a087a174b78132707031b184a07481939843914390438043734170414031 1 7 (-52735460867288) box27679_11_gram265 box27679_11_gram266
private theorem box27679_11_gram264_checked : box27679_11_gram264.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram258_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram264_run box27679_11_gram264_left_eq box27679_11_gram264_right_eq box27679_11_gram265_checked box27679_11_gram266_checked

def box27679_11_gram258 : Tree 12 := .split 2 0x70317341 3 4 (156003550849997) box27679_11_gram259 box27679_11_gram264
private theorem box27679_11_gram258_checked : box27679_11_gram258.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram257_left = true :=
  Tree.checkToFrom_split_eq box27679_11_gram258_run box27679_11_gram258_left_eq box27679_11_gram258_right_eq box27679_11_gram259_checked box27679_11_gram264_checked

private def box27679_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram257_right.bind (run row27679Orientation.signs 32 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085baa8b7a097a087a395a97497a375a35493b5732173807375a1b781a471a3415341327021303210a187a8b47094b384b174a17421739571a4715471974173419731))).map Grid.toRows)
private def box27679_11_gram267_run0 : Option (Grid 12) := box27679_11_gram267_run0Rows.map Grid.ofRows
private theorem box27679_11_gram267_run0_eq : (box27679_11_gram257_right.bind (run row27679Orientation.signs 32 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085baa8b7a097a087a395a97497a375a35493b5732173807375a1b781a471a3415341327021303210a187a8b47094b384b174a17421739571a4715471974173419731)) = box27679_11_gram267_run0 := by decide +kernel

private def box27679_11_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_11_gram267_run0.bind (run row27679Orientation.signs 23 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085ba))).map Grid.toRows)
private def box27679_11_gram267_run32 : Option (Grid 12) := box27679_11_gram267_run32Rows.map Grid.ofRows
private theorem box27679_11_gram267_run32_eq : (box27679_11_gram267_run0.bind (run row27679Orientation.signs 23 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085ba)) = box27679_11_gram267_run32 := by decide +kernel

private theorem box27679_11_gram267_run : box27679_11_gram257_right.bind (run row27679Orientation.signs 55 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085baa8b7a097a087a395a97497a375a35493b5732173807375a1b781a471a3415341327021303210a187a8b47094b384b174a17421739571a4715471974173419731) = box27679_11_gram267_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085baa8b7a097a087a395a97497a375a35493b5732173807375a1b781a471a3415341327021303210a187a8b47094b384b174a17421739571a4715471974173419731 box27679_11_gram267_run0_eq (box27679_11_gram267_run32_eq)

def box27679_11_gram267 : Tree 12 := .close 55 0x765373627632327173417321213032103265719497a375a352732173765375818571a3415341a4902130321085baa8b7a097a087a395a97497a375a35493b5732173807375a1b781a471a3415341327021303210a187a8b47094b384b174a17421739571a4715471974173419731
private theorem box27679_11_gram267_checked : box27679_11_gram267.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box27679_11_gram267_run (by decide +kernel)

def box27679_11_gram257 : Tree 12 := .split 5 0x91405493914390434031 1 7 (-43655630713225) box27679_11_gram258 box27679_11_gram267
theorem box27679_11_gram257_checked : box27679_11_gram257.checkToFrom row27679Orientation.signs (fun _ => false) box27679_11_gram235_right = true :=
  Tree.checkToFrom_split_eq box27679_11_gram257_run box27679_11_gram257_left_eq box27679_11_gram257_right_eq box27679_11_gram258_checked box27679_11_gram267_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
