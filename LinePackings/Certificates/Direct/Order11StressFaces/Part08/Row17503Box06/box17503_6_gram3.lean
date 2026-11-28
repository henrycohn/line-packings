module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram2_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_6_gram3_run0 : Option (Grid 11) := box17503_6_gram3_run0Rows.map Grid.ofRows
private theorem box17503_6_gram3_run0_eq : (box17503_6_gram2_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_6_gram3_run0 := by decide +kernel

private theorem box17503_6_gram3_run : box17503_6_gram2_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_6_gram3_run0 :=
  box17503_6_gram3_run0_eq

private def box17503_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram3_run0 0 0 1 10 (44590193718657) false).map Grid.toRows)
private def box17503_6_gram3_left : Option (Grid 11) := box17503_6_gram3_leftRows.map Grid.ofRows
private theorem box17503_6_gram3_left_eq : splitChild? row17503Orientation.signs box17503_6_gram3_run0 0 0 1 10 (44590193718657) false = box17503_6_gram3_left := by decide +kernel

private def box17503_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram3_run0 0 0 1 10 (44590193718657) true).map Grid.toRows)
private def box17503_6_gram3_right : Option (Grid 11) := box17503_6_gram3_rightRows.map Grid.ofRows
private theorem box17503_6_gram3_right_eq : splitChild? row17503Orientation.signs box17503_6_gram3_run0 0 0 1 10 (44590193718657) true = box17503_6_gram3_right := by decide +kernel

private def box17503_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram3_left.bind (run row17503Orientation.signs 4 0xa041408184a1a871))).map Grid.toRows)
private def box17503_6_gram4_run0 : Option (Grid 11) := box17503_6_gram4_run0Rows.map Grid.ofRows
private theorem box17503_6_gram4_run0_eq : (box17503_6_gram3_left.bind (run row17503Orientation.signs 4 0xa041408184a1a871)) = box17503_6_gram4_run0 := by decide +kernel

private theorem box17503_6_gram4_run : box17503_6_gram3_left.bind (run row17503Orientation.signs 4 0xa041408184a1a871) = box17503_6_gram4_run0 :=
  box17503_6_gram4_run0_eq

private def box17503_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram4_run0 0 0 1 8 (54389788925566) false).map Grid.toRows)
private def box17503_6_gram4_left : Option (Grid 11) := box17503_6_gram4_leftRows.map Grid.ofRows
private theorem box17503_6_gram4_left_eq : splitChild? row17503Orientation.signs box17503_6_gram4_run0 0 0 1 8 (54389788925566) false = box17503_6_gram4_left := by decide +kernel

private def box17503_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram4_run0 0 0 1 8 (54389788925566) true).map Grid.toRows)
private def box17503_6_gram4_right : Option (Grid 11) := box17503_6_gram4_rightRows.map Grid.ofRows
private theorem box17503_6_gram4_right_eq : splitChild? row17503Orientation.signs box17503_6_gram4_run0 0 0 1 8 (54389788925566) true = box17503_6_gram4_right := by decide +kernel

private def box17503_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_6_gram5_run0 : Option (Grid 11) := box17503_6_gram5_run0Rows.map Grid.ofRows
private theorem box17503_6_gram5_run0_eq : (box17503_6_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_6_gram5_run0 := by decide +kernel

private theorem box17503_6_gram5_run : box17503_6_gram4_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_6_gram5_run0 :=
  box17503_6_gram5_run0_eq

def box17503_6_gram5 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_6_gram5_checked : box17503_6_gram5.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram5_run (by decide +kernel)

private def box17503_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram4_right.bind (run row17503Orientation.signs 3 0x50a2a0818031))).map Grid.toRows)
private def box17503_6_gram6_run0 : Option (Grid 11) := box17503_6_gram6_run0Rows.map Grid.ofRows
private theorem box17503_6_gram6_run0_eq : (box17503_6_gram4_right.bind (run row17503Orientation.signs 3 0x50a2a0818031)) = box17503_6_gram6_run0 := by decide +kernel

private theorem box17503_6_gram6_run : box17503_6_gram4_right.bind (run row17503Orientation.signs 3 0x50a2a0818031) = box17503_6_gram6_run0 :=
  box17503_6_gram6_run0_eq

private def box17503_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram6_run0 0 0 8 10 (-154881205529941) false).map Grid.toRows)
private def box17503_6_gram6_left : Option (Grid 11) := box17503_6_gram6_leftRows.map Grid.ofRows
private theorem box17503_6_gram6_left_eq : splitChild? row17503Orientation.signs box17503_6_gram6_run0 0 0 8 10 (-154881205529941) false = box17503_6_gram6_left := by decide +kernel

private def box17503_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram6_run0 0 0 8 10 (-154881205529941) true).map Grid.toRows)
private def box17503_6_gram6_right : Option (Grid 11) := box17503_6_gram6_rightRows.map Grid.ofRows
private theorem box17503_6_gram6_right_eq : splitChild? row17503Orientation.signs box17503_6_gram6_run0 0 0 8 10 (-154881205529941) true = box17503_6_gram6_right := by decide +kernel

private def box17503_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram6_left.bind (run row17503Orientation.signs 8 0x8075508282a1a28182718031218075a882a5a2857183817387a1))).map Grid.toRows)
private def box17503_6_gram7_run0 : Option (Grid 11) := box17503_6_gram7_run0Rows.map Grid.ofRows
private theorem box17503_6_gram7_run0_eq : (box17503_6_gram6_left.bind (run row17503Orientation.signs 8 0x8075508282a1a28182718031218075a882a5a2857183817387a1)) = box17503_6_gram7_run0 := by decide +kernel

private def box17503_6_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram7_run0.bind (run row17503Orientation.signs 5 0x8075508282a1a2818271))).map Grid.toRows)
private def box17503_6_gram7_run8 : Option (Grid 11) := box17503_6_gram7_run8Rows.map Grid.ofRows
private theorem box17503_6_gram7_run8_eq : (box17503_6_gram7_run0.bind (run row17503Orientation.signs 5 0x8075508282a1a2818271)) = box17503_6_gram7_run8 := by decide +kernel

private theorem box17503_6_gram7_run : box17503_6_gram6_left.bind (run row17503Orientation.signs 13 0x8075508282a1a28182718031218075a882a5a2857183817387a1) = box17503_6_gram7_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8075508282a1a28182718031218075a882a5a2857183817387a1 box17503_6_gram7_run0_eq (box17503_6_gram7_run8_eq)

def box17503_6_gram7 : Tree 11 := .close 13 0x8075508282a1a28182718031218075a882a5a2857183817387a1
private theorem box17503_6_gram7_checked : box17503_6_gram7.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram7_run (by decide +kernel)

private def box17503_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram6_right.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_6_gram8_run0 : Option (Grid 11) := box17503_6_gram8_run0Rows.map Grid.ofRows
private theorem box17503_6_gram8_run0_eq : (box17503_6_gram6_right.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_6_gram8_run0 := by decide +kernel

private theorem box17503_6_gram8_run : box17503_6_gram6_right.bind (run row17503Orientation.signs 1 0x87a1) = box17503_6_gram8_run0 :=
  box17503_6_gram8_run0_eq

def box17503_6_gram8 : Tree 11 := .close 1 0x87a1
private theorem box17503_6_gram8_checked : box17503_6_gram8.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram8_run (by decide +kernel)

def box17503_6_gram6 : Tree 11 := .split 3 0x50a2a0818031 8 10 (-154881205529941) box17503_6_gram7 box17503_6_gram8
private theorem box17503_6_gram6_checked : box17503_6_gram6.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram6_run box17503_6_gram6_left_eq box17503_6_gram6_right_eq box17503_6_gram7_checked box17503_6_gram8_checked

def box17503_6_gram4 : Tree 11 := .split 4 0xa041408184a1a871 1 8 (54389788925566) box17503_6_gram5 box17503_6_gram6
private theorem box17503_6_gram4_checked : box17503_6_gram4.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram4_run box17503_6_gram4_left_eq box17503_6_gram4_right_eq box17503_6_gram5_checked box17503_6_gram6_checked

private theorem box17503_6_gram9_run : box17503_6_gram3_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram3_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram3_right

private def box17503_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram3_right 0 0 8 10 (-146347924167766) false).map Grid.toRows)
private def box17503_6_gram9_left : Option (Grid 11) := box17503_6_gram9_leftRows.map Grid.ofRows
private theorem box17503_6_gram9_left_eq : splitChild? row17503Orientation.signs box17503_6_gram3_right 0 0 8 10 (-146347924167766) false = box17503_6_gram9_left := by decide +kernel

private def box17503_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram3_right 0 0 8 10 (-146347924167766) true).map Grid.toRows)
private def box17503_6_gram9_right : Option (Grid 11) := box17503_6_gram9_rightRows.map Grid.ofRows
private theorem box17503_6_gram9_right_eq : splitChild? row17503Orientation.signs box17503_6_gram3_right 0 0 8 10 (-146347924167766) true = box17503_6_gram9_right := by decide +kernel

private def box17503_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram9_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285))).map Grid.toRows)
private def box17503_6_gram10_run0 : Option (Grid 11) := box17503_6_gram10_run0Rows.map Grid.ofRows
private theorem box17503_6_gram10_run0_eq : (box17503_6_gram9_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285)) = box17503_6_gram10_run0 := by decide +kernel

private theorem box17503_6_gram10_run : box17503_6_gram9_left.bind (run row17503Orientation.signs 4 0x82a5a28582a5a285) = box17503_6_gram10_run0 :=
  box17503_6_gram10_run0_eq

private def box17503_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram10_run0 0 0 1 8 (49364742922310) false).map Grid.toRows)
private def box17503_6_gram10_left : Option (Grid 11) := box17503_6_gram10_leftRows.map Grid.ofRows
private theorem box17503_6_gram10_left_eq : splitChild? row17503Orientation.signs box17503_6_gram10_run0 0 0 1 8 (49364742922310) false = box17503_6_gram10_left := by decide +kernel

private def box17503_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram10_run0 0 0 1 8 (49364742922310) true).map Grid.toRows)
private def box17503_6_gram10_right : Option (Grid 11) := box17503_6_gram10_rightRows.map Grid.ofRows
private theorem box17503_6_gram10_right_eq : splitChild? row17503Orientation.signs box17503_6_gram10_run0 0 0 1 8 (49364742922310) true = box17503_6_gram10_right := by decide +kernel

private def box17503_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram10_left.bind (run row17503Orientation.signs 3 0xa18787a18731))).map Grid.toRows)
private def box17503_6_gram11_run0 : Option (Grid 11) := box17503_6_gram11_run0Rows.map Grid.ofRows
private theorem box17503_6_gram11_run0_eq : (box17503_6_gram10_left.bind (run row17503Orientation.signs 3 0xa18787a18731)) = box17503_6_gram11_run0 := by decide +kernel

private theorem box17503_6_gram11_run : box17503_6_gram10_left.bind (run row17503Orientation.signs 3 0xa18787a18731) = box17503_6_gram11_run0 :=
  box17503_6_gram11_run0_eq

def box17503_6_gram11 : Tree 11 := .close 3 0xa18787a18731
private theorem box17503_6_gram11_checked : box17503_6_gram11.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram11_run (by decide +kernel)

private def box17503_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram10_right.bind (run row17503Orientation.signs 7 0x421032104081218084a170818031))).map Grid.toRows)
private def box17503_6_gram12_run0 : Option (Grid 11) := box17503_6_gram12_run0Rows.map Grid.ofRows
private theorem box17503_6_gram12_run0_eq : (box17503_6_gram10_right.bind (run row17503Orientation.signs 7 0x421032104081218084a170818031)) = box17503_6_gram12_run0 := by decide +kernel

private theorem box17503_6_gram12_run : box17503_6_gram10_right.bind (run row17503Orientation.signs 7 0x421032104081218084a170818031) = box17503_6_gram12_run0 :=
  box17503_6_gram12_run0_eq

private def box17503_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram12_run0 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram12_left : Option (Grid 11) := box17503_6_gram12_leftRows.map Grid.ofRows
private theorem box17503_6_gram12_left_eq : splitChild? row17503Orientation.signs box17503_6_gram12_run0 0 0 1 10 (70029626330934) false = box17503_6_gram12_left := by decide +kernel

private def box17503_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram12_run0 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram12_right : Option (Grid 11) := box17503_6_gram12_rightRows.map Grid.ofRows
private theorem box17503_6_gram12_right_eq : splitChild? row17503Orientation.signs box17503_6_gram12_run0 0 0 1 10 (70029626330934) true = box17503_6_gram12_right := by decide +kernel

private def box17503_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram12_left.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5a240904142804281408184a1a081a041))).map Grid.toRows)
private def box17503_6_gram13_run0 : Option (Grid 11) := box17503_6_gram13_run0Rows.map Grid.ofRows
private theorem box17503_6_gram13_run0_eq : (box17503_6_gram12_left.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5a240904142804281408184a1a081a041)) = box17503_6_gram13_run0 := by decide +kernel

private def box17503_6_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram13_run0.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5))).map Grid.toRows)
private def box17503_6_gram13_run8 : Option (Grid 11) := box17503_6_gram13_run8Rows.map Grid.ofRows
private theorem box17503_6_gram13_run8_eq : (box17503_6_gram13_run0.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5)) = box17503_6_gram13_run8 := by decide +kernel

private def box17503_6_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram13_run8.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321))).map Grid.toRows)
private def box17503_6_gram13_run16 : Option (Grid 11) := box17503_6_gram13_run16Rows.map Grid.ofRows
private theorem box17503_6_gram13_run16_eq : (box17503_6_gram13_run8.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321)) = box17503_6_gram13_run16 := by decide +kernel

private def box17503_6_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram13_run16.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a982))).map Grid.toRows)
private def box17503_6_gram13_run24 : Option (Grid 11) := box17503_6_gram13_run24Rows.map Grid.ofRows
private theorem box17503_6_gram13_run24_eq : (box17503_6_gram13_run16.bind (run row17503Orientation.signs 8 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a982)) = box17503_6_gram13_run24 := by decide +kernel

private def box17503_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram13_run24.bind (run row17503Orientation.signs 6 0xa921a9802180219892769076))).map Grid.toRows)
private def box17503_6_gram13_run32 : Option (Grid 11) := box17503_6_gram13_run32Rows.map Grid.ofRows
private theorem box17503_6_gram13_run32_eq : (box17503_6_gram13_run24.bind (run row17503Orientation.signs 6 0xa921a9802180219892769076)) = box17503_6_gram13_run32 := by decide +kernel

private theorem box17503_6_gram13_run : box17503_6_gram12_left.bind (run row17503Orientation.signs 38 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5a240904142804281408184a1a081a041) = box17503_6_gram13_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5a240904142804281408184a1a081a041 box17503_6_gram13_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5 box17503_6_gram13_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321 box17503_6_gram13_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a982 box17503_6_gram13_run24_eq (box17503_6_gram13_run32_eq))))

def box17503_6_gram13 : Tree 11 := .close 38 0xa921a980218021989276907682a5a28570a4a07374a291a281a2a9826072976292a182a172a1a981a821a321218082a5a28582a1a2404280218082a5a240904142804281408184a1a081a041
private theorem box17503_6_gram13_checked : box17503_6_gram13.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram13_run (by decide +kernel)

private def box17503_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram12_right.bind (run row17503Orientation.signs 6 0x90414280428184a0a081a041))).map Grid.toRows)
private def box17503_6_gram14_run0 : Option (Grid 11) := box17503_6_gram14_run0Rows.map Grid.ofRows
private theorem box17503_6_gram14_run0_eq : (box17503_6_gram12_right.bind (run row17503Orientation.signs 6 0x90414280428184a0a081a041)) = box17503_6_gram14_run0 := by decide +kernel

private theorem box17503_6_gram14_run : box17503_6_gram12_right.bind (run row17503Orientation.signs 6 0x90414280428184a0a081a041) = box17503_6_gram14_run0 :=
  box17503_6_gram14_run0_eq

private def box17503_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram14_run0 0 0 8 10 (-171787356780043) false).map Grid.toRows)
private def box17503_6_gram14_left : Option (Grid 11) := box17503_6_gram14_leftRows.map Grid.ofRows
private theorem box17503_6_gram14_left_eq : splitChild? row17503Orientation.signs box17503_6_gram14_run0 0 0 8 10 (-171787356780043) false = box17503_6_gram14_left := by decide +kernel

private def box17503_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram14_run0 0 0 8 10 (-171787356780043) true).map Grid.toRows)
private def box17503_6_gram14_right : Option (Grid 11) := box17503_6_gram14_rightRows.map Grid.ofRows
private theorem box17503_6_gram14_right_eq : splitChild? row17503Orientation.signs box17503_6_gram14_run0 0 0 8 10 (-171787356780043) true = box17503_6_gram14_right := by decide +kernel

private def box17503_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram14_left.bind (run row17503Orientation.signs 2 0x918484a0))).map Grid.toRows)
private def box17503_6_gram15_run0 : Option (Grid 11) := box17503_6_gram15_run0Rows.map Grid.ofRows
private theorem box17503_6_gram15_run0_eq : (box17503_6_gram14_left.bind (run row17503Orientation.signs 2 0x918484a0)) = box17503_6_gram15_run0 := by decide +kernel

private theorem box17503_6_gram15_run : box17503_6_gram14_left.bind (run row17503Orientation.signs 2 0x918484a0) = box17503_6_gram15_run0 :=
  box17503_6_gram15_run0_eq

private def box17503_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram15_run0 0 0 1 8 (74008417333978) false).map Grid.toRows)
private def box17503_6_gram15_left : Option (Grid 11) := box17503_6_gram15_leftRows.map Grid.ofRows
private theorem box17503_6_gram15_left_eq : splitChild? row17503Orientation.signs box17503_6_gram15_run0 0 0 1 8 (74008417333978) false = box17503_6_gram15_left := by decide +kernel

private def box17503_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram15_run0 0 0 1 8 (74008417333978) true).map Grid.toRows)
private def box17503_6_gram15_right : Option (Grid 11) := box17503_6_gram15_rightRows.map Grid.ofRows
private theorem box17503_6_gram15_right_eq : splitChild? row17503Orientation.signs box17503_6_gram15_run0 0 0 1 8 (74008417333978) true = box17503_6_gram15_right := by decide +kernel

private def box17503_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram15_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1a28172818271a241a98042802180908487a1a0818031))).map Grid.toRows)
private def box17503_6_gram16_run0 : Option (Grid 11) := box17503_6_gram16_run0Rows.map Grid.ofRows
private theorem box17503_6_gram16_run0_eq : (box17503_6_gram15_left.bind (run row17503Orientation.signs 8 0x9276976297a192a1a28172818271a241a98042802180908487a1a0818031)) = box17503_6_gram16_run0 := by decide +kernel

private def box17503_6_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram16_run0.bind (run row17503Orientation.signs 7 0x9276976297a192a1a28172818271))).map Grid.toRows)
private def box17503_6_gram16_run8 : Option (Grid 11) := box17503_6_gram16_run8Rows.map Grid.ofRows
private theorem box17503_6_gram16_run8_eq : (box17503_6_gram16_run0.bind (run row17503Orientation.signs 7 0x9276976297a192a1a28172818271)) = box17503_6_gram16_run8 := by decide +kernel

private theorem box17503_6_gram16_run : box17503_6_gram15_left.bind (run row17503Orientation.signs 15 0x9276976297a192a1a28172818271a241a98042802180908487a1a0818031) = box17503_6_gram16_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9276976297a192a1a28172818271a241a98042802180908487a1a0818031 box17503_6_gram16_run0_eq (box17503_6_gram16_run8_eq)

def box17503_6_gram16 : Tree 11 := .close 15 0x9276976297a192a1a28172818271a241a98042802180908487a1a0818031
private theorem box17503_6_gram16_checked : box17503_6_gram16.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram16_run (by decide +kernel)

private def box17503_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram15_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a18231a980218082a5a285a08182318031))).map Grid.toRows)
private def box17503_6_gram17_run0 : Option (Grid 11) := box17503_6_gram17_run0Rows.map Grid.ofRows
private theorem box17503_6_gram17_run0_eq : (box17503_6_gram15_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a182a18231a980218082a5a285a08182318031)) = box17503_6_gram17_run0 := by decide +kernel

private def box17503_6_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram17_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a1))).map Grid.toRows)
private def box17503_6_gram17_run8 : Option (Grid 11) := box17503_6_gram17_run8Rows.map Grid.ofRows
private theorem box17503_6_gram17_run8_eq : (box17503_6_gram17_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a182a1)) = box17503_6_gram17_run8 := by decide +kernel

private theorem box17503_6_gram17_run : box17503_6_gram15_right.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a182a18231a980218082a5a285a08182318031) = box17503_6_gram17_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a182a18231a980218082a5a285a08182318031 box17503_6_gram17_run0_eq (box17503_6_gram17_run8_eq)

def box17503_6_gram17 : Tree 11 := .close 14 0x21a77296a28597a192a182a18231a980218082a5a285a08182318031
private theorem box17503_6_gram17_checked : box17503_6_gram17.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram17_run (by decide +kernel)

def box17503_6_gram15 : Tree 11 := .split 2 0x918484a0 1 8 (74008417333978) box17503_6_gram16 box17503_6_gram17
private theorem box17503_6_gram15_checked : box17503_6_gram15.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram15_run box17503_6_gram15_left_eq box17503_6_gram15_right_eq box17503_6_gram16_checked box17503_6_gram17_checked

private def box17503_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram14_right.bind (run row17503Orientation.signs 8 0xa382a3212180321021a882a5a28582a1a240a081))).map Grid.toRows)
private def box17503_6_gram18_run0 : Option (Grid 11) := box17503_6_gram18_run0Rows.map Grid.ofRows
private theorem box17503_6_gram18_run0_eq : (box17503_6_gram14_right.bind (run row17503Orientation.signs 8 0xa382a3212180321021a882a5a28582a1a240a081)) = box17503_6_gram18_run0 := by decide +kernel

private def box17503_6_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram18_run0.bind (run row17503Orientation.signs 2 0xa382a321))).map Grid.toRows)
private def box17503_6_gram18_run8 : Option (Grid 11) := box17503_6_gram18_run8Rows.map Grid.ofRows
private theorem box17503_6_gram18_run8_eq : (box17503_6_gram18_run0.bind (run row17503Orientation.signs 2 0xa382a321)) = box17503_6_gram18_run8 := by decide +kernel

private theorem box17503_6_gram18_run : box17503_6_gram14_right.bind (run row17503Orientation.signs 10 0xa382a3212180321021a882a5a28582a1a240a081) = box17503_6_gram18_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa382a3212180321021a882a5a28582a1a240a081 box17503_6_gram18_run0_eq (box17503_6_gram18_run8_eq)

def box17503_6_gram18 : Tree 11 := .close 10 0xa382a3212180321021a882a5a28582a1a240a081
private theorem box17503_6_gram18_checked : box17503_6_gram18.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram18_run (by decide +kernel)

def box17503_6_gram14 : Tree 11 := .split 6 0x90414280428184a0a081a041 8 10 (-171787356780043) box17503_6_gram15 box17503_6_gram18
private theorem box17503_6_gram14_checked : box17503_6_gram14.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram14_run box17503_6_gram14_left_eq box17503_6_gram14_right_eq box17503_6_gram15_checked box17503_6_gram18_checked

def box17503_6_gram12 : Tree 11 := .split 7 0x421032104081218084a170818031 1 10 (70029626330934) box17503_6_gram13 box17503_6_gram14
private theorem box17503_6_gram12_checked : box17503_6_gram12.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram12_run box17503_6_gram12_left_eq box17503_6_gram12_right_eq box17503_6_gram13_checked box17503_6_gram14_checked

def box17503_6_gram10 : Tree 11 := .split 4 0x82a5a28582a5a285 1 8 (49364742922310) box17503_6_gram11 box17503_6_gram12
private theorem box17503_6_gram10_checked : box17503_6_gram10.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram10_run box17503_6_gram10_left_eq box17503_6_gram10_right_eq box17503_6_gram11_checked box17503_6_gram12_checked

private theorem box17503_6_gram19_run : box17503_6_gram9_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram9_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram9_right

private def box17503_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram9_right 0 0 1 8 (54763150635064) false).map Grid.toRows)
private def box17503_6_gram19_left : Option (Grid 11) := box17503_6_gram19_leftRows.map Grid.ofRows
private theorem box17503_6_gram19_left_eq : splitChild? row17503Orientation.signs box17503_6_gram9_right 0 0 1 8 (54763150635064) false = box17503_6_gram19_left := by decide +kernel

private def box17503_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram9_right 0 0 1 8 (54763150635064) true).map Grid.toRows)
private def box17503_6_gram19_right : Option (Grid 11) := box17503_6_gram19_rightRows.map Grid.ofRows
private theorem box17503_6_gram19_right_eq : splitChild? row17503Orientation.signs box17503_6_gram9_right 0 0 1 8 (54763150635064) true = box17503_6_gram19_right := by decide +kernel

private def box17503_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram19_left.bind (run row17503Orientation.signs 3 0x87a1a8718731))).map Grid.toRows)
private def box17503_6_gram20_run0 : Option (Grid 11) := box17503_6_gram20_run0Rows.map Grid.ofRows
private theorem box17503_6_gram20_run0_eq : (box17503_6_gram19_left.bind (run row17503Orientation.signs 3 0x87a1a8718731)) = box17503_6_gram20_run0 := by decide +kernel

private theorem box17503_6_gram20_run : box17503_6_gram19_left.bind (run row17503Orientation.signs 3 0x87a1a8718731) = box17503_6_gram20_run0 :=
  box17503_6_gram20_run0_eq

def box17503_6_gram20 : Tree 11 := .close 3 0x87a1a8718731
private theorem box17503_6_gram20_checked : box17503_6_gram20.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram20_run (by decide +kernel)

private def box17503_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram19_right.bind (run row17503Orientation.signs 2 0x408184a1))).map Grid.toRows)
private def box17503_6_gram21_run0 : Option (Grid 11) := box17503_6_gram21_run0Rows.map Grid.ofRows
private theorem box17503_6_gram21_run0_eq : (box17503_6_gram19_right.bind (run row17503Orientation.signs 2 0x408184a1)) = box17503_6_gram21_run0 := by decide +kernel

private theorem box17503_6_gram21_run : box17503_6_gram19_right.bind (run row17503Orientation.signs 2 0x408184a1) = box17503_6_gram21_run0 :=
  box17503_6_gram21_run0_eq

private def box17503_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram21_run0 0 0 1 10 (70029626330934) false).map Grid.toRows)
private def box17503_6_gram21_left : Option (Grid 11) := box17503_6_gram21_leftRows.map Grid.ofRows
private theorem box17503_6_gram21_left_eq : splitChild? row17503Orientation.signs box17503_6_gram21_run0 0 0 1 10 (70029626330934) false = box17503_6_gram21_left := by decide +kernel

private def box17503_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram21_run0 0 0 1 10 (70029626330934) true).map Grid.toRows)
private def box17503_6_gram21_right : Option (Grid 11) := box17503_6_gram21_rightRows.map Grid.ofRows
private theorem box17503_6_gram21_right_eq : splitChild? row17503Orientation.signs box17503_6_gram21_run0 0 0 1 10 (70029626330934) true = box17503_6_gram21_right := by decide +kernel

private def box17503_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram21_left.bind (run row17503Orientation.signs 2 0xa18787a1))).map Grid.toRows)
private def box17503_6_gram22_run0 : Option (Grid 11) := box17503_6_gram22_run0Rows.map Grid.ofRows
private theorem box17503_6_gram22_run0_eq : (box17503_6_gram21_left.bind (run row17503Orientation.signs 2 0xa18787a1)) = box17503_6_gram22_run0 := by decide +kernel

private theorem box17503_6_gram22_run : box17503_6_gram21_left.bind (run row17503Orientation.signs 2 0xa18787a1) = box17503_6_gram22_run0 :=
  box17503_6_gram22_run0_eq

def box17503_6_gram22 : Tree 11 := .close 2 0xa18787a1
private theorem box17503_6_gram22_checked : box17503_6_gram22.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram22_run (by decide +kernel)

private def box17503_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram21_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_6_gram23_run0 : Option (Grid 11) := box17503_6_gram23_run0Rows.map Grid.ofRows
private theorem box17503_6_gram23_run0_eq : (box17503_6_gram21_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram23_run0 := by decide +kernel

private theorem box17503_6_gram23_run : box17503_6_gram21_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram23_run0 :=
  box17503_6_gram23_run0_eq

private def box17503_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram23_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram23_left : Option (Grid 11) := box17503_6_gram23_leftRows.map Grid.ofRows
private theorem box17503_6_gram23_left_eq : splitChild? row17503Orientation.signs box17503_6_gram23_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram23_left := by decide +kernel

private def box17503_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram23_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram23_right : Option (Grid 11) := box17503_6_gram23_rightRows.map Grid.ofRows
private theorem box17503_6_gram23_right_eq : splitChild? row17503Orientation.signs box17503_6_gram23_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram23_right := by decide +kernel

private def box17503_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram23_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_6_gram24_run0 : Option (Grid 11) := box17503_6_gram24_run0Rows.map Grid.ofRows
private theorem box17503_6_gram24_run0_eq : (box17503_6_gram23_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_6_gram24_run0 := by decide +kernel

private theorem box17503_6_gram24_run : box17503_6_gram23_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_6_gram24_run0 :=
  box17503_6_gram24_run0_eq

private def box17503_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram24_run0 0 0 1 8 (76707621190355) false).map Grid.toRows)
private def box17503_6_gram24_left : Option (Grid 11) := box17503_6_gram24_leftRows.map Grid.ofRows
private theorem box17503_6_gram24_left_eq : splitChild? row17503Orientation.signs box17503_6_gram24_run0 0 0 1 8 (76707621190355) false = box17503_6_gram24_left := by decide +kernel

private def box17503_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram24_run0 0 0 1 8 (76707621190355) true).map Grid.toRows)
private def box17503_6_gram24_right : Option (Grid 11) := box17503_6_gram24_rightRows.map Grid.ofRows
private theorem box17503_6_gram24_right_eq : splitChild? row17503Orientation.signs box17503_6_gram24_run0 0 0 1 8 (76707621190355) true = box17503_6_gram24_right := by decide +kernel

private def box17503_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram24_left.bind (run row17503Orientation.signs 2 0x87a18731))).map Grid.toRows)
private def box17503_6_gram25_run0 : Option (Grid 11) := box17503_6_gram25_run0Rows.map Grid.ofRows
private theorem box17503_6_gram25_run0_eq : (box17503_6_gram24_left.bind (run row17503Orientation.signs 2 0x87a18731)) = box17503_6_gram25_run0 := by decide +kernel

private theorem box17503_6_gram25_run : box17503_6_gram24_left.bind (run row17503Orientation.signs 2 0x87a18731) = box17503_6_gram25_run0 :=
  box17503_6_gram25_run0_eq

def box17503_6_gram25 : Tree 11 := .close 2 0x87a18731
private theorem box17503_6_gram25_checked : box17503_6_gram25.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram25_run (by decide +kernel)

private def box17503_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram24_right.bind (run row17503Orientation.signs 8 0xa2808270a250723070a850a8a087708350a287a1a0818031))).map Grid.toRows)
private def box17503_6_gram26_run0 : Option (Grid 11) := box17503_6_gram26_run0Rows.map Grid.ofRows
private theorem box17503_6_gram26_run0_eq : (box17503_6_gram24_right.bind (run row17503Orientation.signs 8 0xa2808270a250723070a850a8a087708350a287a1a0818031)) = box17503_6_gram26_run0 := by decide +kernel

private def box17503_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram26_run0.bind (run row17503Orientation.signs 4 0xa2808270a2507230))).map Grid.toRows)
private def box17503_6_gram26_run8 : Option (Grid 11) := box17503_6_gram26_run8Rows.map Grid.ofRows
private theorem box17503_6_gram26_run8_eq : (box17503_6_gram26_run0.bind (run row17503Orientation.signs 4 0xa2808270a2507230)) = box17503_6_gram26_run8 := by decide +kernel

private theorem box17503_6_gram26_run : box17503_6_gram24_right.bind (run row17503Orientation.signs 12 0xa2808270a250723070a850a8a087708350a287a1a0818031) = box17503_6_gram26_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa2808270a250723070a850a8a087708350a287a1a0818031 box17503_6_gram26_run0_eq (box17503_6_gram26_run8_eq)

def box17503_6_gram26 : Tree 11 := .close 12 0xa2808270a250723070a850a8a087708350a287a1a0818031
private theorem box17503_6_gram26_checked : box17503_6_gram26.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram26_run (by decide +kernel)

def box17503_6_gram24 : Tree 11 := .split 1 0x82a5 1 8 (76707621190355) box17503_6_gram25 box17503_6_gram26
private theorem box17503_6_gram24_checked : box17503_6_gram24.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram23_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram24_run box17503_6_gram24_left_eq box17503_6_gram24_right_eq box17503_6_gram25_checked box17503_6_gram26_checked

private def box17503_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram23_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_6_gram27_run0 : Option (Grid 11) := box17503_6_gram27_run0Rows.map Grid.ofRows
private theorem box17503_6_gram27_run0_eq : (box17503_6_gram23_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_6_gram27_run0 := by decide +kernel

private theorem box17503_6_gram27_run : box17503_6_gram23_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_6_gram27_run0 :=
  box17503_6_gram27_run0_eq

def box17503_6_gram27 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_6_gram27_checked : box17503_6_gram27.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram27_run (by decide +kernel)

def box17503_6_gram23 : Tree 11 := .split 1 0xa041 8 10 (-120908491555489) box17503_6_gram24 box17503_6_gram27
private theorem box17503_6_gram23_checked : box17503_6_gram23.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram23_run box17503_6_gram23_left_eq box17503_6_gram23_right_eq box17503_6_gram24_checked box17503_6_gram27_checked

def box17503_6_gram21 : Tree 11 := .split 2 0x408184a1 1 10 (70029626330934) box17503_6_gram22 box17503_6_gram23
private theorem box17503_6_gram21_checked : box17503_6_gram21.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram21_run box17503_6_gram21_left_eq box17503_6_gram21_right_eq box17503_6_gram22_checked box17503_6_gram23_checked

def box17503_6_gram19 : Tree 11 := .split 0 0x0 1 8 (54763150635064) box17503_6_gram20 box17503_6_gram21
private theorem box17503_6_gram19_checked : box17503_6_gram19.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram19_run box17503_6_gram19_left_eq box17503_6_gram19_right_eq box17503_6_gram20_checked box17503_6_gram21_checked

def box17503_6_gram9 : Tree 11 := .split 0 0x0 8 10 (-146347924167766) box17503_6_gram10 box17503_6_gram19
private theorem box17503_6_gram9_checked : box17503_6_gram9.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram9_run box17503_6_gram9_left_eq box17503_6_gram9_right_eq box17503_6_gram10_checked box17503_6_gram19_checked

def box17503_6_gram3 : Tree 11 := .split 1 0x8731 1 10 (44590193718657) box17503_6_gram4 box17503_6_gram9
theorem box17503_6_gram3_checked : box17503_6_gram3.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram3_run box17503_6_gram3_left_eq box17503_6_gram3_right_eq box17503_6_gram4_checked box17503_6_gram9_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
