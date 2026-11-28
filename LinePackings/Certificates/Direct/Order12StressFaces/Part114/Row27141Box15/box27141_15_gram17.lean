module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

/-! # Gram checks for row 27141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram1_right.bind (run row27141Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27141_15_gram17_run0 : Option (Grid 12) := box27141_15_gram17_run0Rows.map Grid.ofRows
private theorem box27141_15_gram17_run0_eq : (box27141_15_gram1_right.bind (run row27141Orientation.signs 1 0x6394)) = box27141_15_gram17_run0 := by decide +kernel

private theorem box27141_15_gram17_run : box27141_15_gram1_right.bind (run row27141Orientation.signs 1 0x6394) = box27141_15_gram17_run0 :=
  box27141_15_gram17_run0_eq

private def box27141_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram17_run0 0 0 1 6 (77740127095028) false).map Grid.toRows)
private def box27141_15_gram17_left : Option (Grid 12) := box27141_15_gram17_leftRows.map Grid.ofRows
private theorem box27141_15_gram17_left_eq : splitChild? row27141Orientation.signs box27141_15_gram17_run0 0 0 1 6 (77740127095028) false = box27141_15_gram17_left := by decide +kernel

private def box27141_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram17_run0 0 0 1 6 (77740127095028) true).map Grid.toRows)
private def box27141_15_gram17_right : Option (Grid 12) := box27141_15_gram17_rightRows.map Grid.ofRows
private theorem box27141_15_gram17_right_eq : splitChild? row27141Orientation.signs box27141_15_gram17_run0 0 0 1 6 (77740127095028) true = box27141_15_gram17_right := by decide +kernel

private def box27141_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram17_left.bind (run row27141Orientation.signs 23 0x418384638163865386b164b1b4a1b691ba618461b651634186b961b5b1a5b165a165a16484a3b691ba6186516351))).map Grid.toRows)
private def box27141_15_gram18_run0 : Option (Grid 12) := box27141_15_gram18_run0Rows.map Grid.ofRows
private theorem box27141_15_gram18_run0_eq : (box27141_15_gram17_left.bind (run row27141Orientation.signs 23 0x418384638163865386b164b1b4a1b691ba618461b651634186b961b5b1a5b165a165a16484a3b691ba6186516351)) = box27141_15_gram18_run0 := by decide +kernel

private theorem box27141_15_gram18_run : box27141_15_gram17_left.bind (run row27141Orientation.signs 23 0x418384638163865386b164b1b4a1b691ba618461b651634186b961b5b1a5b165a165a16484a3b691ba6186516351) = box27141_15_gram18_run0 :=
  box27141_15_gram18_run0_eq

def box27141_15_gram18 : Tree 12 := .close 23 0x418384638163865386b164b1b4a1b691ba618461b651634186b961b5b1a5b165a165a16484a3b691ba6186516351
private theorem box27141_15_gram18_checked : box27141_15_gram18.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram18_run (by decide +kernel)

private def box27141_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram17_right.bind (run row27141Orientation.signs 1 0xb691))).map Grid.toRows)
private def box27141_15_gram19_run0 : Option (Grid 12) := box27141_15_gram19_run0Rows.map Grid.ofRows
private theorem box27141_15_gram19_run0_eq : (box27141_15_gram17_right.bind (run row27141Orientation.signs 1 0xb691)) = box27141_15_gram19_run0 := by decide +kernel

private theorem box27141_15_gram19_run : box27141_15_gram17_right.bind (run row27141Orientation.signs 1 0xb691) = box27141_15_gram19_run0 :=
  box27141_15_gram19_run0_eq

private def box27141_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram19_run0 0 0 4 6 (-56106633152703) false).map Grid.toRows)
private def box27141_15_gram19_left : Option (Grid 12) := box27141_15_gram19_leftRows.map Grid.ofRows
private theorem box27141_15_gram19_left_eq : splitChild? row27141Orientation.signs box27141_15_gram19_run0 0 0 4 6 (-56106633152703) false = box27141_15_gram19_left := by decide +kernel

private def box27141_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram19_run0 0 0 4 6 (-56106633152703) true).map Grid.toRows)
private def box27141_15_gram19_right : Option (Grid 12) := box27141_15_gram19_rightRows.map Grid.ofRows
private theorem box27141_15_gram19_right_eq : splitChild? row27141Orientation.signs box27141_15_gram19_run0 0 0 4 6 (-56106633152703) true = box27141_15_gram19_right := by decide +kernel

private def box27141_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram19_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964))).map Grid.toRows)
private def box27141_15_gram20_run0 : Option (Grid 12) := box27141_15_gram20_run0Rows.map Grid.ofRows
private theorem box27141_15_gram20_run0_eq : (box27141_15_gram19_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964)) = box27141_15_gram20_run0 := by decide +kernel

private theorem box27141_15_gram20_run : box27141_15_gram19_left.bind (run row27141Orientation.signs 4 0x639493a463a4a964) = box27141_15_gram20_run0 :=
  box27141_15_gram20_run0_eq

private def box27141_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram20_run0 0 0 1 6 (99733248854096) false).map Grid.toRows)
private def box27141_15_gram20_left : Option (Grid 12) := box27141_15_gram20_leftRows.map Grid.ofRows
private theorem box27141_15_gram20_left_eq : splitChild? row27141Orientation.signs box27141_15_gram20_run0 0 0 1 6 (99733248854096) false = box27141_15_gram20_left := by decide +kernel

private def box27141_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram20_run0 0 0 1 6 (99733248854096) true).map Grid.toRows)
private def box27141_15_gram20_right : Option (Grid 12) := box27141_15_gram20_rightRows.map Grid.ofRows
private theorem box27141_15_gram20_right_eq : splitChild? row27141Orientation.signs box27141_15_gram20_run0 0 0 1 6 (99733248854096) true = box27141_15_gram20_right := by decide +kernel

private def box27141_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram20_left.bind (run row27141Orientation.signs 11 0x906490b1b06160416431b065614360435043b6516341))).map Grid.toRows)
private def box27141_15_gram21_run0 : Option (Grid 12) := box27141_15_gram21_run0Rows.map Grid.ofRows
private theorem box27141_15_gram21_run0_eq : (box27141_15_gram20_left.bind (run row27141Orientation.signs 11 0x906490b1b06160416431b065614360435043b6516341)) = box27141_15_gram21_run0 := by decide +kernel

private theorem box27141_15_gram21_run : box27141_15_gram20_left.bind (run row27141Orientation.signs 11 0x906490b1b06160416431b065614360435043b6516341) = box27141_15_gram21_run0 :=
  box27141_15_gram21_run0_eq

def box27141_15_gram21 : Tree 12 := .close 11 0x906490b1b06160416431b065614360435043b6516341
private theorem box27141_15_gram21_checked : box27141_15_gram21.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram21_run (by decide +kernel)

private def box27141_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram20_right.bind (run row27141Orientation.signs 3 0x504154615061))).map Grid.toRows)
private def box27141_15_gram22_run0 : Option (Grid 12) := box27141_15_gram22_run0Rows.map Grid.ofRows
private theorem box27141_15_gram22_run0_eq : (box27141_15_gram20_right.bind (run row27141Orientation.signs 3 0x504154615061)) = box27141_15_gram22_run0 := by decide +kernel

private theorem box27141_15_gram22_run : box27141_15_gram20_right.bind (run row27141Orientation.signs 3 0x504154615061) = box27141_15_gram22_run0 :=
  box27141_15_gram22_run0_eq

private def box27141_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram22_run0 0 0 4 6 (-69221763752253) false).map Grid.toRows)
private def box27141_15_gram22_left : Option (Grid 12) := box27141_15_gram22_leftRows.map Grid.ofRows
private theorem box27141_15_gram22_left_eq : splitChild? row27141Orientation.signs box27141_15_gram22_run0 0 0 4 6 (-69221763752253) false = box27141_15_gram22_left := by decide +kernel

private def box27141_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram22_run0 0 0 4 6 (-69221763752253) true).map Grid.toRows)
private def box27141_15_gram22_right : Option (Grid 12) := box27141_15_gram22_rightRows.map Grid.ofRows
private theorem box27141_15_gram22_right_eq : splitChild? row27141Orientation.signs box27141_15_gram22_run0 0 0 4 6 (-69221763752253) true = box27141_15_gram22_right := by decide +kernel

private def box27141_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram22_left.bind (run row27141Orientation.signs 7 0x904386b9b496936463a460a46394))).map Grid.toRows)
private def box27141_15_gram23_run0 : Option (Grid 12) := box27141_15_gram23_run0Rows.map Grid.ofRows
private theorem box27141_15_gram23_run0_eq : (box27141_15_gram22_left.bind (run row27141Orientation.signs 7 0x904386b9b496936463a460a46394)) = box27141_15_gram23_run0 := by decide +kernel

private theorem box27141_15_gram23_run : box27141_15_gram22_left.bind (run row27141Orientation.signs 7 0x904386b9b496936463a460a46394) = box27141_15_gram23_run0 :=
  box27141_15_gram23_run0_eq

private def box27141_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram23_run0 0 0 1 6 (110729809733630) false).map Grid.toRows)
private def box27141_15_gram23_left : Option (Grid 12) := box27141_15_gram23_leftRows.map Grid.ofRows
private theorem box27141_15_gram23_left_eq : splitChild? row27141Orientation.signs box27141_15_gram23_run0 0 0 1 6 (110729809733630) false = box27141_15_gram23_left := by decide +kernel

private def box27141_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram23_run0 0 0 1 6 (110729809733630) true).map Grid.toRows)
private def box27141_15_gram23_right : Option (Grid 12) := box27141_15_gram23_rightRows.map Grid.ofRows
private theorem box27141_15_gram23_right_eq : splitChild? row27141Orientation.signs box27141_15_gram23_run0 0 0 1 6 (110729809733630) true = box27141_15_gram23_right := by decide +kernel

private def box27141_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram23_left.bind (run row27141Orientation.signs 32 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690b490216032509840b640864091405410b16580b46094b0649064b65484635461526150616041b4902160b065869460949064b654846354635263865360436341))).map Grid.toRows)
private def box27141_15_gram24_run0 : Option (Grid 12) := box27141_15_gram24_run0Rows.map Grid.ofRows
private theorem box27141_15_gram24_run0_eq : (box27141_15_gram23_left.bind (run row27141Orientation.signs 32 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690b490216032509840b640864091405410b16580b46094b0649064b65484635461526150616041b4902160b065869460949064b654846354635263865360436341)) = box27141_15_gram24_run0 := by decide +kernel

private def box27141_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram24_run0.bind (run row27141Orientation.signs 24 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690))).map Grid.toRows)
private def box27141_15_gram24_run32 : Option (Grid 12) := box27141_15_gram24_run32Rows.map Grid.ofRows
private theorem box27141_15_gram24_run32_eq : (box27141_15_gram24_run0.bind (run row27141Orientation.signs 24 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690)) = box27141_15_gram24_run32 := by decide +kernel

private theorem box27141_15_gram24_run : box27141_15_gram23_left.bind (run row27141Orientation.signs 56 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690b490216032509840b640864091405410b16580b46094b0649064b65484635461526150616041b4902160b065869460949064b654846354635263865360436341) = box27141_15_gram24_run32 :=
  run_from_eq row27141Orientation.signs 32 24 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690b490216032509840b640864091405410b16580b46094b0649064b65484635461526150616041b4902160b065869460949064b654846354635263865360436341 box27141_15_gram24_run0_eq (box27141_15_gram24_run32_eq)

def box27141_15_gram24 : Tree 12 := .close 56 0x816286b182b1b691b281b261b64081b982a7b165b684b08491648064a8638463a653a25386b1b691526186415341b690b490216032509840b640864091405410b16580b46094b0649064b65484635461526150616041b4902160b065869460949064b654846354635263865360436341
private theorem box27141_15_gram24_checked : box27141_15_gram24.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram24_run (by decide +kernel)

private def box27141_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram23_right.bind (run row27141Orientation.signs 10 0xb49086b98493b061a041b065a164b69150616041))).map Grid.toRows)
private def box27141_15_gram25_run0 : Option (Grid 12) := box27141_15_gram25_run0Rows.map Grid.ofRows
private theorem box27141_15_gram25_run0_eq : (box27141_15_gram23_right.bind (run row27141Orientation.signs 10 0xb49086b98493b061a041b065a164b69150616041)) = box27141_15_gram25_run0 := by decide +kernel

private theorem box27141_15_gram25_run : box27141_15_gram23_right.bind (run row27141Orientation.signs 10 0xb49086b98493b061a041b065a164b69150616041) = box27141_15_gram25_run0 :=
  box27141_15_gram25_run0_eq

private def box27141_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram25_run0 0 0 4 6 (-75779329052028) false).map Grid.toRows)
private def box27141_15_gram25_left : Option (Grid 12) := box27141_15_gram25_leftRows.map Grid.ofRows
private theorem box27141_15_gram25_left_eq : splitChild? row27141Orientation.signs box27141_15_gram25_run0 0 0 4 6 (-75779329052028) false = box27141_15_gram25_left := by decide +kernel

private def box27141_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram25_run0 0 0 4 6 (-75779329052028) true).map Grid.toRows)
private def box27141_15_gram25_right : Option (Grid 12) := box27141_15_gram25_rightRows.map Grid.ofRows
private theorem box27141_15_gram25_right_eq : splitChild? row27141Orientation.signs box27141_15_gram25_run0 0 0 4 6 (-75779329052028) true = box27141_15_gram25_right := by decide +kernel

private def box27141_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram25_left.bind (run row27141Orientation.signs 25 0xb296b1658694846376a298b1b691b49086b9b1659143a04398b1b691b0919140b165a36493649064863163a460a463946041))).map Grid.toRows)
private def box27141_15_gram26_run0 : Option (Grid 12) := box27141_15_gram26_run0Rows.map Grid.ofRows
private theorem box27141_15_gram26_run0_eq : (box27141_15_gram25_left.bind (run row27141Orientation.signs 25 0xb296b1658694846376a298b1b691b49086b9b1659143a04398b1b691b0919140b165a36493649064863163a460a463946041)) = box27141_15_gram26_run0 := by decide +kernel

private theorem box27141_15_gram26_run : box27141_15_gram25_left.bind (run row27141Orientation.signs 25 0xb296b1658694846376a298b1b691b49086b9b1659143a04398b1b691b0919140b165a36493649064863163a460a463946041) = box27141_15_gram26_run0 :=
  box27141_15_gram26_run0_eq

private def box27141_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram26_run0 0 0 1 6 (116228090173397) false).map Grid.toRows)
private def box27141_15_gram26_left : Option (Grid 12) := box27141_15_gram26_leftRows.map Grid.ofRows
private theorem box27141_15_gram26_left_eq : splitChild? row27141Orientation.signs box27141_15_gram26_run0 0 0 1 6 (116228090173397) false = box27141_15_gram26_left := by decide +kernel

private def box27141_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram26_run0 0 0 1 6 (116228090173397) true).map Grid.toRows)
private def box27141_15_gram26_right : Option (Grid 12) := box27141_15_gram26_rightRows.map Grid.ofRows
private theorem box27141_15_gram26_right_eq : splitChild? row27141Orientation.signs box27141_15_gram26_run0 0 0 1 6 (116228090173397) true = box27141_15_gram26_right := by decide +kernel

private def box27141_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram26_left.bind (run row27141Orientation.signs 32 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084a0648463763286b1b69180915041ba90b4902160325098408640914073a6b06586b480946094a964906484635263a65354615361526150616341604160312160))).map Grid.toRows)
private def box27141_15_gram27_run0 : Option (Grid 12) := box27141_15_gram27_run0Rows.map Grid.ofRows
private theorem box27141_15_gram27_run0_eq : (box27141_15_gram26_left.bind (run row27141Orientation.signs 32 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084a0648463763286b1b69180915041ba90b4902160325098408640914073a6b06586b480946094a964906484635263a65354615361526150616341604160312160)) = box27141_15_gram27_run0 := by decide +kernel

private def box27141_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram27_run0.bind (run row27141Orientation.signs 32 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084))).map Grid.toRows)
private def box27141_15_gram27_run32 : Option (Grid 12) := box27141_15_gram27_run32Rows.map Grid.ofRows
private theorem box27141_15_gram27_run32_eq : (box27141_15_gram27_run0.bind (run row27141Orientation.signs 32 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084)) = box27141_15_gram27_run32 := by decide +kernel

private def box27141_15_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram27_run32.bind (run row27141Orientation.signs 27 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084))).map Grid.toRows)
private def box27141_15_gram27_run64 : Option (Grid 12) := box27141_15_gram27_run64Rows.map Grid.ofRows
private theorem box27141_15_gram27_run64_eq : (box27141_15_gram27_run32.bind (run row27141Orientation.signs 27 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084)) = box27141_15_gram27_run64 := by decide +kernel

private theorem box27141_15_gram27_run : box27141_15_gram26_left.bind (run row27141Orientation.signs 91 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084a0648463763286b1b69180915041ba90b4902160325098408640914073a6b06586b480946094a964906484635263a65354615361526150616341604160312160) = box27141_15_gram27_run64 :=
  run_from_eq row27141Orientation.signs 32 59 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084a0648463763286b1b69180915041ba90b4902160325098408640914073a6b06586b480946094a964906484635263a65354615361526150616341604160312160 box27141_15_gram27_run0_eq (run_from_eq row27141Orientation.signs 32 27 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084 box27141_15_gram27_run32_eq (box27141_15_gram27_run64_eq))

def box27141_15_gram27 : Tree 12 := .close 91 0x716576a375a3763232a0a28773a673867186a6b58694a8638463763298b1b69182618621ba9082a773a671a67386b1658694b684b084a8638463763298b1b691b09182618621b49082a77386b1a586948094b084a8638463a263763298b1b0918261ba90b490325086407386b1a5b06586b480b4b084a0648463763286b1b69180915041ba90b4902160325098408640914073a6b06586b480946094a964906484635263a65354615361526150616341604160312160
private theorem box27141_15_gram27_checked : box27141_15_gram27.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram27_run (by decide +kernel)

private def box27141_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram26_right.bind (run row27141Orientation.signs 18 0x869484633250869498b1b0915261a65173a6b165a1645043b69154615061604186312160))).map Grid.toRows)
private def box27141_15_gram28_run0 : Option (Grid 12) := box27141_15_gram28_run0Rows.map Grid.ofRows
private theorem box27141_15_gram28_run0_eq : (box27141_15_gram26_right.bind (run row27141Orientation.signs 18 0x869484633250869498b1b0915261a65173a6b165a1645043b69154615061604186312160)) = box27141_15_gram28_run0 := by decide +kernel

private theorem box27141_15_gram28_run : box27141_15_gram26_right.bind (run row27141Orientation.signs 18 0x869484633250869498b1b0915261a65173a6b165a1645043b69154615061604186312160) = box27141_15_gram28_run0 :=
  box27141_15_gram28_run0_eq

private def box27141_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram28_run0 0 0 4 6 (-79058111701916) false).map Grid.toRows)
private def box27141_15_gram28_left : Option (Grid 12) := box27141_15_gram28_leftRows.map Grid.ofRows
private theorem box27141_15_gram28_left_eq : splitChild? row27141Orientation.signs box27141_15_gram28_run0 0 0 4 6 (-79058111701916) false = box27141_15_gram28_left := by decide +kernel

private def box27141_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram28_run0 0 0 4 6 (-79058111701916) true).map Grid.toRows)
private def box27141_15_gram28_right : Option (Grid 12) := box27141_15_gram28_rightRows.map Grid.ofRows
private theorem box27141_15_gram28_right_eq : splitChild? row27141Orientation.signs box27141_15_gram28_run0 0 0 4 6 (-79058111701916) true = box27141_15_gram28_right := by decide +kernel

private def box27141_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram28_left.bind (run row27141Orientation.signs 32 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b18261862132a0762070a982a7a28797a6b1a58694a964a863846398b1a2618261a6518631ba90216063a460a48694a964a364a1649164a064906484637062763263416041))).map Grid.toRows)
private def box27141_15_gram29_run0 : Option (Grid 12) := box27141_15_gram29_run0Rows.map Grid.ofRows
private theorem box27141_15_gram29_run0_eq : (box27141_15_gram28_left.bind (run row27141Orientation.signs 32 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b18261862132a0762070a982a7a28797a6b1a58694a964a863846398b1a2618261a6518631ba90216063a460a48694a964a364a1649164a064906484637062763263416041)) = box27141_15_gram29_run0 := by decide +kernel

private def box27141_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram29_run0.bind (run row27141Orientation.signs 17 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b182618621))).map Grid.toRows)
private def box27141_15_gram29_run32 : Option (Grid 12) := box27141_15_gram29_run32Rows.map Grid.ofRows
private theorem box27141_15_gram29_run32_eq : (box27141_15_gram29_run0.bind (run row27141Orientation.signs 17 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b182618621)) = box27141_15_gram29_run32 := by decide +kernel

private theorem box27141_15_gram29_run : box27141_15_gram28_left.bind (run row27141Orientation.signs 49 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b18261862132a0762070a982a7a28797a6b1a58694a964a863846398b1a2618261a6518631ba90216063a460a48694a964a364a1649164a064906484637062763263416041) = box27141_15_gram29_run32 :=
  run_from_eq row27141Orientation.signs 32 17 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b18261862132a0762070a982a7a28797a6b1a58694a964a863846398b1a2618261a6518631ba90216063a460a48694a964a364a1649164a064906484637062763263416041 box27141_15_gram29_run0_eq (box27141_15_gram29_run32_eq)

def box27141_15_gram29 : Tree 12 := .close 49 0xa86386a263a2a8628632826132a082a7a287a8768694a8638463a26398b18261862132a0762070a982a7a28797a6b1a58694a964a863846398b1a2618261a6518631ba90216063a460a48694a964a364a1649164a064906484637062763263416041
private theorem box27141_15_gram29_checked : box27141_15_gram29.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram29_run (by decide +kernel)

private def box27141_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram28_right.bind (run row27141Orientation.signs 24 0x86948463864086948094846398b1864073a6b165869480437632b69173a654a384639143a3649364a064906453616341))).map Grid.toRows)
private def box27141_15_gram30_run0 : Option (Grid 12) := box27141_15_gram30_run0Rows.map Grid.ofRows
private theorem box27141_15_gram30_run0_eq : (box27141_15_gram28_right.bind (run row27141Orientation.signs 24 0x86948463864086948094846398b1864073a6b165869480437632b69173a654a384639143a3649364a064906453616341)) = box27141_15_gram30_run0 := by decide +kernel

private theorem box27141_15_gram30_run : box27141_15_gram28_right.bind (run row27141Orientation.signs 24 0x86948463864086948094846398b1864073a6b165869480437632b69173a654a384639143a3649364a064906453616341) = box27141_15_gram30_run0 :=
  box27141_15_gram30_run0_eq

private def box27141_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram30_run0 0 0 1 6 (118977230393281) false).map Grid.toRows)
private def box27141_15_gram30_left : Option (Grid 12) := box27141_15_gram30_leftRows.map Grid.ofRows
private theorem box27141_15_gram30_left_eq : splitChild? row27141Orientation.signs box27141_15_gram30_run0 0 0 1 6 (118977230393281) false = box27141_15_gram30_left := by decide +kernel

private def box27141_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram30_run0 0 0 1 6 (118977230393281) true).map Grid.toRows)
private def box27141_15_gram30_right : Option (Grid 12) := box27141_15_gram30_rightRows.map Grid.ofRows
private theorem box27141_15_gram30_right_eq : splitChild? row27141Orientation.signs box27141_15_gram30_run0 0 0 1 6 (118977230393281) true = box27141_15_gram30_right := by decide +kernel

private def box27141_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram30_left.bind (run row27141Orientation.signs 32 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a8638463a263a653763298b1b2615341ba90b4902160325086409140b165b06586948094b084a96490648064b65484635263a653504354615361506163416041b490))).map Grid.toRows)
private def box27141_15_gram31_run0 : Option (Grid 12) := box27141_15_gram31_run0Rows.map Grid.ofRows
private theorem box27141_15_gram31_run0_eq : (box27141_15_gram30_left.bind (run row27141Orientation.signs 32 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a8638463a263a653763298b1b2615341ba90b4902160325086409140b165b06586948094b084a96490648064b65484635263a653504354615361506163416041b490)) = box27141_15_gram31_run0 := by decide +kernel

private def box27141_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram31_run0.bind (run row27141Orientation.signs 15 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a863))).map Grid.toRows)
private def box27141_15_gram31_run32 : Option (Grid 12) := box27141_15_gram31_run32Rows.map Grid.ofRows
private theorem box27141_15_gram31_run32_eq : (box27141_15_gram31_run0.bind (run row27141Orientation.signs 15 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a863)) = box27141_15_gram31_run32 := by decide +kernel

private theorem box27141_15_gram31_run : box27141_15_gram30_left.bind (run row27141Orientation.signs 47 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a8638463a263a653763298b1b2615341ba90b4902160325086409140b165b06586948094b084a96490648064b65484635263a653504354615361506163416041b490) = box27141_15_gram31_run32 :=
  run_from_eq row27141Orientation.signs 32 15 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a8638463a263a653763298b1b2615341ba90b4902160325086409140b165b06586948094b084a96490648064b65484635263a653504354615361506163416041b490 box27141_15_gram31_run0_eq (box27141_15_gram31_run32_eq)

def box27141_15_gram31 : Tree 12 := .close 47 0x312032b821b8b2a882a732a77386a876b3a5b16586948194b6849164a8638463a263a653763298b1b2615341ba90b4902160325086409140b165b06586948094b084a96490648064b65484635263a653504354615361506163416041b490
private theorem box27141_15_gram31_checked : box27141_15_gram31.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram31_run (by decide +kernel)

private def box27141_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram30_right.bind (run row27141Orientation.signs 32 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463a26398b18261a651862132a02160762070a982a7a28797a6b1658694a964a364a1649164a0649064a8638463a263a65370627632b69153618261634160418631))).map Grid.toRows)
private def box27141_15_gram32_run0 : Option (Grid 12) := box27141_15_gram32_run0Rows.map Grid.ofRows
private theorem box27141_15_gram32_run0_eq : (box27141_15_gram30_right.bind (run row27141Orientation.signs 32 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463a26398b18261a651862132a02160762070a982a7a28797a6b1658694a964a364a1649164a0649064a8638463a263a65370627632b69153618261634160418631)) = box27141_15_gram32_run0 := by decide +kernel

private def box27141_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram32_run0.bind (run row27141Orientation.signs 17 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463))).map Grid.toRows)
private def box27141_15_gram32_run32 : Option (Grid 12) := box27141_15_gram32_run32Rows.map Grid.ofRows
private theorem box27141_15_gram32_run32_eq : (box27141_15_gram32_run0.bind (run row27141Orientation.signs 17 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463)) = box27141_15_gram32_run32 := by decide +kernel

private theorem box27141_15_gram32_run : box27141_15_gram30_right.bind (run row27141Orientation.signs 49 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463a26398b18261a651862132a02160762070a982a7a28797a6b1658694a964a364a1649164a0649064a8638463a263a65370627632b69153618261634160418631) = box27141_15_gram32_run32 :=
  run_from_eq row27141Orientation.signs 32 17 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463a26398b18261a651862132a02160762070a982a7a28797a6b1658694a964a364a1649164a0649064a8638463a263a65370627632b69153618261634160418631 box27141_15_gram32_run0_eq (box27141_15_gram32_run32_eq)

def box27141_15_gram32 : Tree 12 := .close 49 0xa38773a67386a8768694a86384637632862132a082a7a28773a673868694a8638463a26398b18261a651862132a02160762070a982a7a28797a6b1658694a964a364a1649164a0649064a8638463a263a65370627632b69153618261634160418631
private theorem box27141_15_gram32_checked : box27141_15_gram32.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram32_run (by decide +kernel)

def box27141_15_gram30 : Tree 12 := .split 24 0x86948463864086948094846398b1864073a6b165869480437632b69173a654a384639143a3649364a064906453616341 1 6 (118977230393281) box27141_15_gram31 box27141_15_gram32
private theorem box27141_15_gram30_checked : box27141_15_gram30.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram30_run box27141_15_gram30_left_eq box27141_15_gram30_right_eq box27141_15_gram31_checked box27141_15_gram32_checked

def box27141_15_gram28 : Tree 12 := .split 18 0x869484633250869498b1b0915261a65173a6b165a1645043b69154615061604186312160 4 6 (-79058111701916) box27141_15_gram29 box27141_15_gram30
private theorem box27141_15_gram28_checked : box27141_15_gram28.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram28_run box27141_15_gram28_left_eq box27141_15_gram28_right_eq box27141_15_gram29_checked box27141_15_gram30_checked

def box27141_15_gram26 : Tree 12 := .split 25 0xb296b1658694846376a298b1b691b49086b9b1659143a04398b1b691b0919140b165a36493649064863163a460a463946041 1 6 (116228090173397) box27141_15_gram27 box27141_15_gram28
private theorem box27141_15_gram26_checked : box27141_15_gram26.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram26_run box27141_15_gram26_left_eq box27141_15_gram26_right_eq box27141_15_gram27_checked box27141_15_gram28_checked

private def box27141_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram25_right.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653b691b091809152615061b490216086409140b16586b480946094a364b0649064846376a2b69153616041b490914086946394b064906484635263865360436341))).map Grid.toRows)
private def box27141_15_gram33_run0 : Option (Grid 12) := box27141_15_gram33_run0Rows.map Grid.ofRows
private theorem box27141_15_gram33_run0_eq : (box27141_15_gram25_right.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653b691b091809152615061b490216086409140b16586b480946094a364b0649064846376a2b69153616041b490914086946394b064906484635263865360436341)) = box27141_15_gram33_run0 := by decide +kernel

private def box27141_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram33_run0.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653))).map Grid.toRows)
private def box27141_15_gram33_run32 : Option (Grid 12) := box27141_15_gram33_run32Rows.map Grid.ofRows
private theorem box27141_15_gram33_run32_eq : (box27141_15_gram33_run0.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653)) = box27141_15_gram33_run32 := by decide +kernel

private def box27141_15_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram33_run32.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b165))).map Grid.toRows)
private def box27141_15_gram33_run64 : Option (Grid 12) := box27141_15_gram33_run64Rows.map Grid.ofRows
private theorem box27141_15_gram33_run64_eq : (box27141_15_gram33_run32.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b165)) = box27141_15_gram33_run64 := by decide +kernel

private def box27141_15_gram33_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram33_run64.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b4))).map Grid.toRows)
private def box27141_15_gram33_run96 : Option (Grid 12) := box27141_15_gram33_run96Rows.map Grid.ofRows
private theorem box27141_15_gram33_run96_eq : (box27141_15_gram33_run64.bind (run row27141Orientation.signs 32 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b4)) = box27141_15_gram33_run96 := by decide +kernel

private def box27141_15_gram33_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram33_run96.bind (run row27141Orientation.signs 20 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b1))).map Grid.toRows)
private def box27141_15_gram33_run128 : Option (Grid 12) := box27141_15_gram33_run128Rows.map Grid.ofRows
private theorem box27141_15_gram33_run128_eq : (box27141_15_gram33_run96.bind (run row27141Orientation.signs 20 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b1)) = box27141_15_gram33_run128 := by decide +kernel

private theorem box27141_15_gram33_run : box27141_15_gram25_right.bind (run row27141Orientation.signs 148 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653b691b091809152615061b490216086409140b16586b480946094a364b0649064846376a2b69153616041b490914086946394b064906484635263865360436341) = box27141_15_gram33_run128 :=
  run_from_eq row27141Orientation.signs 32 116 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653b691b091809152615061b490216086409140b16586b480946094a364b0649064846376a2b69153616041b490914086946394b064906484635263865360436341 box27141_15_gram33_run0_eq (run_from_eq row27141Orientation.signs 32 84 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653 box27141_15_gram33_run32_eq (run_from_eq row27141Orientation.signs 32 52 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b165 box27141_15_gram33_run64_eq (run_from_eq row27141Orientation.signs 32 20 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b4 box27141_15_gram33_run96_eq (box27141_15_gram33_run128_eq))))

def box27141_15_gram33 : Tree 12 := .close 148 0x7062765170a997a87186a876a6b57165869460949764906475a3a86375638463746360a2763298b132a0ba9086a7a28774a673a67386a6b5b16571a48694b684a964a86384637463a263a062763298b1826132a0ba90b49098408640a28797a67386a6b5b16581b48694b684b084a964a8638463a263763298b18261ba90b49086407386a6b5b16581b486948094b684b084a9648463763298b1b091ba90b49086407386a6b5b16586948094b684b0848463763298b1b091ba90b49086407386b16586b480b4b684b08484637632b091b4903250864073a6b16586b480b4b084a964a0648463a653b691b091809152615061b490216086409140b16586b480946094a364b0649064846376a2b69153616041b490914086946394b064906484635263865360436341
private theorem box27141_15_gram33_checked : box27141_15_gram33.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram33_run (by decide +kernel)

def box27141_15_gram25 : Tree 12 := .split 10 0xb49086b98493b061a041b065a164b69150616041 4 6 (-75779329052028) box27141_15_gram26 box27141_15_gram33
private theorem box27141_15_gram25_checked : box27141_15_gram25.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram25_run box27141_15_gram25_left_eq box27141_15_gram25_right_eq box27141_15_gram26_checked box27141_15_gram33_checked

def box27141_15_gram23 : Tree 12 := .split 7 0x904386b9b496936463a460a46394 1 6 (110729809733630) box27141_15_gram24 box27141_15_gram25
private theorem box27141_15_gram23_checked : box27141_15_gram23.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram23_run box27141_15_gram23_left_eq box27141_15_gram23_right_eq box27141_15_gram24_checked box27141_15_gram25_checked

private def box27141_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram22_right.bind (run row27141Orientation.signs 32 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a0648064846386b1b490b640864086b9b496b165b0658094609490648463984390435061b640b41086b99364b6545463b0616041b06593a46394a964865360436341))).map Grid.toRows)
private def box27141_15_gram34_run0 : Option (Grid 12) := box27141_15_gram34_run0Rows.map Grid.ofRows
private theorem box27141_15_gram34_run0_eq : (box27141_15_gram22_right.bind (run row27141Orientation.signs 32 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a0648064846386b1b490b640864086b9b496b165b0658094609490648463984390435061b640b41086b99364b6545463b0616041b06593a46394a964865360436341)) = box27141_15_gram34_run0 := by decide +kernel

private def box27141_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram34_run0.bind (run row27141Orientation.signs 32 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a064))).map Grid.toRows)
private def box27141_15_gram34_run32 : Option (Grid 12) := box27141_15_gram34_run32Rows.map Grid.ofRows
private theorem box27141_15_gram34_run32_eq : (box27141_15_gram34_run0.bind (run row27141Orientation.signs 32 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a064)) = box27141_15_gram34_run32 := by decide +kernel

private def box27141_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram34_run32.bind (run row27141Orientation.signs 32 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b4))).map Grid.toRows)
private def box27141_15_gram34_run64 : Option (Grid 12) := box27141_15_gram34_run64Rows.map Grid.ofRows
private theorem box27141_15_gram34_run64_eq : (box27141_15_gram34_run32.bind (run row27141Orientation.signs 32 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b4)) = box27141_15_gram34_run64 := by decide +kernel

private def box27141_15_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram34_run64.bind (run row27141Orientation.signs 9 0x106560b450a4b6846184b084a06286b184b1))).map Grid.toRows)
private def box27141_15_gram34_run96 : Option (Grid 12) := box27141_15_gram34_run96Rows.map Grid.ofRows
private theorem box27141_15_gram34_run96_eq : (box27141_15_gram34_run64.bind (run row27141Orientation.signs 9 0x106560b450a4b6846184b084a06286b184b1)) = box27141_15_gram34_run96 := by decide +kernel

private theorem box27141_15_gram34_run : box27141_15_gram22_right.bind (run row27141Orientation.signs 105 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a0648064846386b1b490b640864086b9b496b165b0658094609490648463984390435061b640b41086b99364b6545463b0616041b06593a46394a964865360436341) = box27141_15_gram34_run96 :=
  run_from_eq row27141Orientation.signs 32 73 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a0648064846386b1b490b640864086b9b496b165b0658094609490648463984390435061b640b41086b99364b6545463b0616041b06593a46394a964865360436341 box27141_15_gram34_run0_eq (run_from_eq row27141Orientation.signs 32 41 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a064 box27141_15_gram34_run32_eq (run_from_eq row27141Orientation.signs 32 9 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b4 box27141_15_gram34_run64_eq (box27141_15_gram34_run96_eq)))

def box27141_15_gram34 : Tree 12 := .close 105 0x106560b450a4b6846184b084a06286b184b160b1b691b4816481546150619140a287a6b5b16586b481b4b684b18491846184b084a86398b184b1b481826186416341ba90b4902160ba40a6b5b16586b481b460b4b68491846184b0849084846398b1b48186416341b041ba90b490b16586b480b4b6846184b0848164b06480648463b490864086b480b4b684b084b064a0648064846386b1b490b640864086b9b496b165b0658094609490648463984390435061b640b41086b99364b6545463b0616041b06593a46394a964865360436341
private theorem box27141_15_gram34_checked : box27141_15_gram34.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram34_run (by decide +kernel)

def box27141_15_gram22 : Tree 12 := .split 3 0x504154615061 4 6 (-69221763752253) box27141_15_gram23 box27141_15_gram34
private theorem box27141_15_gram22_checked : box27141_15_gram22.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram22_run box27141_15_gram22_left_eq box27141_15_gram22_right_eq box27141_15_gram23_checked box27141_15_gram34_checked

def box27141_15_gram20 : Tree 12 := .split 4 0x639493a463a4a964 1 6 (99733248854096) box27141_15_gram21 box27141_15_gram22
private theorem box27141_15_gram20_checked : box27141_15_gram20.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram20_run box27141_15_gram20_left_eq box27141_15_gram20_right_eq box27141_15_gram21_checked box27141_15_gram22_checked

private def box27141_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram19_right.bind (run row27141Orientation.signs 31 0x86b48461b48086408430b410b0648064846386b1b6406340b410b16560b4b064b410b06484a3b640b41086b9b061b610b065506160416043634163a1a164))).map Grid.toRows)
private def box27141_15_gram35_run0 : Option (Grid 12) := box27141_15_gram35_run0Rows.map Grid.ofRows
private theorem box27141_15_gram35_run0_eq : (box27141_15_gram19_right.bind (run row27141Orientation.signs 31 0x86b48461b48086408430b410b0648064846386b1b6406340b410b16560b4b064b410b06484a3b640b41086b9b061b610b065506160416043634163a1a164)) = box27141_15_gram35_run0 := by decide +kernel

private theorem box27141_15_gram35_run : box27141_15_gram19_right.bind (run row27141Orientation.signs 31 0x86b48461b48086408430b410b0648064846386b1b6406340b410b16560b4b064b410b06484a3b640b41086b9b061b610b065506160416043634163a1a164) = box27141_15_gram35_run0 :=
  box27141_15_gram35_run0_eq

def box27141_15_gram35 : Tree 12 := .close 31 0x86b48461b48086408430b410b0648064846386b1b6406340b410b16560b4b064b410b06484a3b640b41086b9b061b610b065506160416043634163a1a164
private theorem box27141_15_gram35_checked : box27141_15_gram35.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram35_run (by decide +kernel)

def box27141_15_gram19 : Tree 12 := .split 1 0xb691 4 6 (-56106633152703) box27141_15_gram20 box27141_15_gram35
private theorem box27141_15_gram19_checked : box27141_15_gram19.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram19_run box27141_15_gram19_left_eq box27141_15_gram19_right_eq box27141_15_gram20_checked box27141_15_gram35_checked

def box27141_15_gram17 : Tree 12 := .split 1 0x6394 1 6 (77740127095028) box27141_15_gram18 box27141_15_gram19
theorem box27141_15_gram17_checked : box27141_15_gram17.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram17_run box27141_15_gram17_left_eq box27141_15_gram17_right_eq box27141_15_gram18_checked box27141_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
