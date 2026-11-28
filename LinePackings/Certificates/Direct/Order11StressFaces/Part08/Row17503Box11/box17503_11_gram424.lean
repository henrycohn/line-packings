module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram408_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_11_gram424_run0 : Option (Grid 11) := box17503_11_gram424_run0Rows.map Grid.ofRows
private theorem box17503_11_gram424_run0_eq : (box17503_11_gram408_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_11_gram424_run0 := by decide +kernel

private theorem box17503_11_gram424_run : box17503_11_gram408_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_11_gram424_run0 :=
  box17503_11_gram424_run0_eq

private def box17503_11_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram424_run0 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram424_left : Option (Grid 11) := box17503_11_gram424_leftRows.map Grid.ofRows
private theorem box17503_11_gram424_left_eq : splitChild? row17503Orientation.signs box17503_11_gram424_run0 0 0 1 10 (87089276379343) false = box17503_11_gram424_left := by decide +kernel

private def box17503_11_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram424_run0 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram424_right : Option (Grid 11) := box17503_11_gram424_rightRows.map Grid.ofRows
private theorem box17503_11_gram424_right_eq : splitChild? row17503Orientation.signs box17503_11_gram424_run0 0 0 1 10 (87089276379343) true = box17503_11_gram424_right := by decide +kernel

private theorem box17503_11_gram425_run : box17503_11_gram424_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram424_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram424_left

private def box17503_11_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram424_left 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram425_left : Option (Grid 11) := box17503_11_gram425_leftRows.map Grid.ofRows
private theorem box17503_11_gram425_left_eq : splitChild? row17503Orientation.signs box17503_11_gram424_left 0 0 8 10 (-112041907122223) false = box17503_11_gram425_left := by decide +kernel

private def box17503_11_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram424_left 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram425_right : Option (Grid 11) := box17503_11_gram425_rightRows.map Grid.ofRows
private theorem box17503_11_gram425_right_eq : splitChild? row17503Orientation.signs box17503_11_gram424_left 0 0 8 10 (-112041907122223) true = box17503_11_gram425_right := by decide +kernel

private def box17503_11_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram425_left.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a8a28584a1))).map Grid.toRows)
private def box17503_11_gram426_run0 : Option (Grid 11) := box17503_11_gram426_run0Rows.map Grid.ofRows
private theorem box17503_11_gram426_run0_eq : (box17503_11_gram425_left.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a8a28584a1)) = box17503_11_gram426_run0 := by decide +kernel

private theorem box17503_11_gram426_run : box17503_11_gram425_left.bind (run row17503Orientation.signs 8 0xa041403197a14381a94191a8a28584a1) = box17503_11_gram426_run0 :=
  box17503_11_gram426_run0_eq

private def box17503_11_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram426_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram426_left : Option (Grid 11) := box17503_11_gram426_leftRows.map Grid.ofRows
private theorem box17503_11_gram426_left_eq : splitChild? row17503Orientation.signs box17503_11_gram426_run0 0 0 1 8 (187267179800668) false = box17503_11_gram426_left := by decide +kernel

private def box17503_11_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram426_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram426_right : Option (Grid 11) := box17503_11_gram426_rightRows.map Grid.ofRows
private theorem box17503_11_gram426_right_eq : splitChild? row17503Orientation.signs box17503_11_gram426_run0 0 0 1 8 (187267179800668) true = box17503_11_gram426_right := by decide +kernel

private def box17503_11_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram426_left.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a82150512051a850a884a14381a0818031))).map Grid.toRows)
private def box17503_11_gram427_run0 : Option (Grid 11) := box17503_11_gram427_run0Rows.map Grid.ofRows
private theorem box17503_11_gram427_run0_eq : (box17503_11_gram426_left.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a82150512051a850a884a14381a0818031)) = box17503_11_gram427_run0 := by decide +kernel

private def box17503_11_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram427_run0.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a8))).map Grid.toRows)
private def box17503_11_gram427_run8 : Option (Grid 11) := box17503_11_gram427_run8Rows.map Grid.ofRows
private theorem box17503_11_gram427_run8_eq : (box17503_11_gram427_run0.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a8)) = box17503_11_gram427_run8 := by decide +kernel

private def box17503_11_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram427_run8.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a251))).map Grid.toRows)
private def box17503_11_gram427_run16 : Option (Grid 11) := box17503_11_gram427_run16Rows.map Grid.ofRows
private theorem box17503_11_gram427_run16_eq : (box17503_11_gram427_run8.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a251)) = box17503_11_gram427_run16 := by decide +kernel

private def box17503_11_gram427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram427_run16.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a2))).map Grid.toRows)
private def box17503_11_gram427_run24 : Option (Grid 11) := box17503_11_gram427_run24Rows.map Grid.ofRows
private theorem box17503_11_gram427_run24_eq : (box17503_11_gram427_run16.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a2)) = box17503_11_gram427_run24 := by decide +kernel

private def box17503_11_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram427_run24.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381))).map Grid.toRows)
private def box17503_11_gram427_run32 : Option (Grid 11) := box17503_11_gram427_run32Rows.map Grid.ofRows
private theorem box17503_11_gram427_run32_eq : (box17503_11_gram427_run24.bind (run row17503Orientation.signs 8 0x20848254849342934392934292a142a19381)) = box17503_11_gram427_run32 := by decide +kernel

private def box17503_11_gram427_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram427_run32.bind (run row17503Orientation.signs 1 0x2084))).map Grid.toRows)
private def box17503_11_gram427_run40 : Option (Grid 11) := box17503_11_gram427_run40Rows.map Grid.ofRows
private theorem box17503_11_gram427_run40_eq : (box17503_11_gram427_run32.bind (run row17503Orientation.signs 1 0x2084)) = box17503_11_gram427_run40 := by decide +kernel

private theorem box17503_11_gram427_run : box17503_11_gram426_left.bind (run row17503Orientation.signs 41 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a82150512051a850a884a14381a0818031) = box17503_11_gram427_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a82150512051a850a884a14381a0818031 box17503_11_gram427_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a8 box17503_11_gram427_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a251 box17503_11_gram427_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a2 box17503_11_gram427_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x20848254849342934392934292a142a19381 box17503_11_gram427_run32_eq (box17503_11_gram427_run40_eq)))))

def box17503_11_gram427 : Tree 11 := .close 41 0x20848254849342934392934292a142a19381a251a94121a0321021a94298927691a292a1a251725182a021a0927682a5a2517251425121a075a154a1a251403151a82150512051a850a884a14381a0818031
private theorem box17503_11_gram427_checked : box17503_11_gram427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram426_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram427_run (by decide +kernel)

private def box17503_11_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram426_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a1a3814381a08184318031))).map Grid.toRows)
private def box17503_11_gram428_run0 : Option (Grid 11) := box17503_11_gram428_run0Rows.map Grid.ofRows
private theorem box17503_11_gram428_run0_eq : (box17503_11_gram426_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a1a3814381a08184318031)) = box17503_11_gram428_run0 := by decide +kernel

private def box17503_11_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a8))).map Grid.toRows)
private def box17503_11_gram428_run8 : Option (Grid 11) := box17503_11_gram428_run8Rows.map Grid.ofRows
private theorem box17503_11_gram428_run8_eq : (box17503_11_gram428_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a8)) = box17503_11_gram428_run8 := by decide +kernel

private def box17503_11_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a1))).map Grid.toRows)
private def box17503_11_gram428_run16 : Option (Grid 11) := box17503_11_gram428_run16Rows.map Grid.ofRows
private theorem box17503_11_gram428_run16_eq : (box17503_11_gram428_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a1)) = box17503_11_gram428_run16 := by decide +kernel

private def box17503_11_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989543))).map Grid.toRows)
private def box17503_11_gram428_run24 : Option (Grid 11) := box17503_11_gram428_run24Rows.map Grid.ofRows
private theorem box17503_11_gram428_run24_eq : (box17503_11_gram428_run16.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989543)) = box17503_11_gram428_run24 := by decide +kernel

private def box17503_11_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a251))).map Grid.toRows)
private def box17503_11_gram428_run32 : Option (Grid 11) := box17503_11_gram428_run32Rows.map Grid.ofRows
private theorem box17503_11_gram428_run32_eq : (box17503_11_gram428_run24.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a251)) = box17503_11_gram428_run32 := by decide +kernel

private def box17503_11_gram428_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run32.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210))).map Grid.toRows)
private def box17503_11_gram428_run40 : Option (Grid 11) := box17503_11_gram428_run40Rows.map Grid.ofRows
private theorem box17503_11_gram428_run40_eq : (box17503_11_gram428_run32.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210)) = box17503_11_gram428_run40 := by decide +kernel

private def box17503_11_gram428_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run40.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a285))).map Grid.toRows)
private def box17503_11_gram428_run48 : Option (Grid 11) := box17503_11_gram428_run48Rows.map Grid.ofRows
private theorem box17503_11_gram428_run48_eq : (box17503_11_gram428_run40.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a28572a1a271823121a032107296a285)) = box17503_11_gram428_run48 := by decide +kernel

private def box17503_11_gram428_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram428_run48.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5))).map Grid.toRows)
private def box17503_11_gram428_run56 : Option (Grid 11) := box17503_11_gram428_run56Rows.map Grid.ofRows
private theorem box17503_11_gram428_run56_eq : (box17503_11_gram428_run48.bind (run row17503Orientation.signs 5 0x321021a932a8927682a5)) = box17503_11_gram428_run56 := by decide +kernel

private theorem box17503_11_gram428_run : box17503_11_gram426_right.bind (run row17503Orientation.signs 61 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a1a3814381a08184318031) = box17503_11_gram428_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a1a3814381a08184318031 box17503_11_gram428_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a8 box17503_11_gram428_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a1 box17503_11_gram428_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989543 box17503_11_gram428_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a251 box17503_11_gram428_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210 box17503_11_gram428_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a8927682a5a28572a1a271823121a032107296a285 box17503_11_gram428_run48_eq (box17503_11_gram428_run56_eq)))))))

def box17503_11_gram428 : Tree 11 := .close 61 0x321021a932a8927682a5a28572a1a271823121a032107296a28592a1823121a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a05198954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a1a3814381a08184318031
private theorem box17503_11_gram428_checked : box17503_11_gram428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram426_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram428_run (by decide +kernel)

def box17503_11_gram426 : Tree 11 := .split 8 0xa041403197a14381a94191a8a28584a1 1 8 (187267179800668) box17503_11_gram427 box17503_11_gram428
private theorem box17503_11_gram426_checked : box17503_11_gram426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram425_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram426_run box17503_11_gram426_left_eq box17503_11_gram426_right_eq box17503_11_gram427_checked box17503_11_gram428_checked

private def box17503_11_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram425_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_11_gram429_run0 : Option (Grid 11) := box17503_11_gram429_run0Rows.map Grid.ofRows
private theorem box17503_11_gram429_run0_eq : (box17503_11_gram425_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_11_gram429_run0 := by decide +kernel

private theorem box17503_11_gram429_run : box17503_11_gram425_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_11_gram429_run0 :=
  box17503_11_gram429_run0_eq

private def box17503_11_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram429_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram429_left : Option (Grid 11) := box17503_11_gram429_leftRows.map Grid.ofRows
private theorem box17503_11_gram429_left_eq : splitChild? row17503Orientation.signs box17503_11_gram429_run0 0 0 1 8 (187267179800668) false = box17503_11_gram429_left := by decide +kernel

private def box17503_11_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram429_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram429_right : Option (Grid 11) := box17503_11_gram429_rightRows.map Grid.ofRows
private theorem box17503_11_gram429_right_eq : splitChild? row17503Orientation.signs box17503_11_gram429_run0 0 0 1 8 (187267179800668) true = box17503_11_gram429_right := by decide +kernel

private def box17503_11_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram429_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031512050a89384918484a140a1a0818031))).map Grid.toRows)
private def box17503_11_gram430_run0 : Option (Grid 11) := box17503_11_gram430_run0Rows.map Grid.ofRows
private theorem box17503_11_gram430_run0_eq : (box17503_11_gram429_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031512050a89384918484a140a1a0818031)) = box17503_11_gram430_run0 := by decide +kernel

private def box17503_11_gram430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram430_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031))).map Grid.toRows)
private def box17503_11_gram430_run8 : Option (Grid 11) := box17503_11_gram430_run8Rows.map Grid.ofRows
private theorem box17503_11_gram430_run8_eq : (box17503_11_gram430_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031)) = box17503_11_gram430_run8 := by decide +kernel

private def box17503_11_gram430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram430_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0))).map Grid.toRows)
private def box17503_11_gram430_run16 : Option (Grid 11) := box17503_11_gram430_run16Rows.map Grid.ofRows
private theorem box17503_11_gram430_run16_eq : (box17503_11_gram430_run8.bind (run row17503Orientation.signs 8 0x8051512021a99276a28597a1725182a021a0)) = box17503_11_gram430_run16 := by decide +kernel

private def box17503_11_gram430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram430_run16.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_11_gram430_run24 : Option (Grid 11) := box17503_11_gram430_run24Rows.map Grid.ofRows
private theorem box17503_11_gram430_run24_eq : (box17503_11_gram430_run16.bind (run row17503Orientation.signs 1 0x8051)) = box17503_11_gram430_run24 := by decide +kernel

private theorem box17503_11_gram430_run : box17503_11_gram429_left.bind (run row17503Orientation.signs 25 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031512050a89384918484a140a1a0818031) = box17503_11_gram430_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031512050a89384918484a140a1a0818031 box17503_11_gram430_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031 box17503_11_gram430_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a99276a28597a1725182a021a0 box17503_11_gram430_run16_eq (box17503_11_gram430_run24_eq)))

def box17503_11_gram430 : Tree 11 := .close 25 0x8051512021a99276a28597a1725182a021a0a98075a1a25151a8908490a1a9419031512050a89384918484a140a1a0818031
private theorem box17503_11_gram430_checked : box17503_11_gram430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram429_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram430_run (by decide +kernel)

private def box17503_11_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram429_right.bind (run row17503Orientation.signs 4 0x512050a8a0818031))).map Grid.toRows)
private def box17503_11_gram431_run0 : Option (Grid 11) := box17503_11_gram431_run0Rows.map Grid.ofRows
private theorem box17503_11_gram431_run0_eq : (box17503_11_gram429_right.bind (run row17503Orientation.signs 4 0x512050a8a0818031)) = box17503_11_gram431_run0 := by decide +kernel

private theorem box17503_11_gram431_run : box17503_11_gram429_right.bind (run row17503Orientation.signs 4 0x512050a8a0818031) = box17503_11_gram431_run0 :=
  box17503_11_gram431_run0_eq

private def box17503_11_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram431_run0 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram431_left : Option (Grid 11) := box17503_11_gram431_leftRows.map Grid.ofRows
private theorem box17503_11_gram431_left_eq : splitChild? row17503Orientation.signs box17503_11_gram431_run0 0 0 8 10 (-105803749436503) false = box17503_11_gram431_left := by decide +kernel

private def box17503_11_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram431_run0 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram431_right : Option (Grid 11) := box17503_11_gram431_rightRows.map Grid.ofRows
private theorem box17503_11_gram431_right_eq : splitChild? row17503Orientation.signs box17503_11_gram431_run0 0 0 8 10 (-105803749436503) true = box17503_11_gram431_right := by decide +kernel

private def box17503_11_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram431_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a2517251502121a097a175a1a251a941215091a851a850a8a081))).map Grid.toRows)
private def box17503_11_gram432_run0 : Option (Grid 11) := box17503_11_gram432_run0Rows.map Grid.ofRows
private theorem box17503_11_gram432_run0_eq : (box17503_11_gram431_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a2517251502121a097a175a1a251a941215091a851a850a8a081)) = box17503_11_gram432_run0 := by decide +kernel

private def box17503_11_gram432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram432_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a2517251502121a097a1))).map Grid.toRows)
private def box17503_11_gram432_run8 : Option (Grid 11) := box17503_11_gram432_run8Rows.map Grid.ofRows
private theorem box17503_11_gram432_run8_eq : (box17503_11_gram432_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a2517251502121a097a1)) = box17503_11_gram432_run8 := by decide +kernel

private def box17503_11_gram432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram432_run8.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_11_gram432_run16 : Option (Grid 11) := box17503_11_gram432_run16Rows.map Grid.ofRows
private theorem box17503_11_gram432_run16_eq : (box17503_11_gram432_run8.bind (run row17503Orientation.signs 1 0x8051)) = box17503_11_gram432_run16 := by decide +kernel

private theorem box17503_11_gram432_run : box17503_11_gram431_left.bind (run row17503Orientation.signs 17 0x8051512021a99276a2517251502121a097a175a1a251a941215091a851a850a8a081) = box17503_11_gram432_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8051512021a99276a2517251502121a097a175a1a251a941215091a851a850a8a081 box17503_11_gram432_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a99276a2517251502121a097a1 box17503_11_gram432_run8_eq (box17503_11_gram432_run16_eq))

def box17503_11_gram432 : Tree 11 := .close 17 0x8051512021a99276a2517251502121a097a175a1a251a941215091a851a850a8a081
private theorem box17503_11_gram432_checked : box17503_11_gram432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram431_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram432_run (by decide +kernel)

private def box17503_11_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram431_right.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a097a175a1a251a941215091a851a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram433_run0 : Option (Grid 11) := box17503_11_gram433_run0Rows.map Grid.ofRows
private theorem box17503_11_gram433_run0_eq : (box17503_11_gram431_right.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a097a175a1a251a941215091a851a8918484a1a081)) = box17503_11_gram433_run0 := by decide +kernel

private def box17503_11_gram433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram433_run0.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a097a175a1))).map Grid.toRows)
private def box17503_11_gram433_run8 : Option (Grid 11) := box17503_11_gram433_run8Rows.map Grid.ofRows
private theorem box17503_11_gram433_run8_eq : (box17503_11_gram433_run0.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a097a175a1)) = box17503_11_gram433_run8 := by decide +kernel

private theorem box17503_11_gram433_run : box17503_11_gram431_right.bind (run row17503Orientation.signs 16 0x512021a99276a251725121a097a175a1a251a941215091a851a8918484a1a081) = box17503_11_gram433_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x512021a99276a251725121a097a175a1a251a941215091a851a8918484a1a081 box17503_11_gram433_run0_eq (box17503_11_gram433_run8_eq)

def box17503_11_gram433 : Tree 11 := .close 16 0x512021a99276a251725121a097a175a1a251a941215091a851a8918484a1a081
private theorem box17503_11_gram433_checked : box17503_11_gram433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram431_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram433_run (by decide +kernel)

def box17503_11_gram431 : Tree 11 := .split 4 0x512050a8a0818031 8 10 (-105803749436503) box17503_11_gram432 box17503_11_gram433
private theorem box17503_11_gram431_checked : box17503_11_gram431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram429_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram431_run box17503_11_gram431_left_eq box17503_11_gram431_right_eq box17503_11_gram432_checked box17503_11_gram433_checked

def box17503_11_gram429 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (187267179800668) box17503_11_gram430 box17503_11_gram431
private theorem box17503_11_gram429_checked : box17503_11_gram429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram425_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram429_run box17503_11_gram429_left_eq box17503_11_gram429_right_eq box17503_11_gram430_checked box17503_11_gram431_checked

def box17503_11_gram425 : Tree 11 := .split 0 0x0 8 10 (-112041907122223) box17503_11_gram426 box17503_11_gram429
private theorem box17503_11_gram425_checked : box17503_11_gram425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram424_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram425_run box17503_11_gram425_left_eq box17503_11_gram425_right_eq box17503_11_gram426_checked box17503_11_gram429_checked

private def box17503_11_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram424_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1))).map Grid.toRows)
private def box17503_11_gram434_run0 : Option (Grid 11) := box17503_11_gram434_run0Rows.map Grid.ofRows
private theorem box17503_11_gram434_run0_eq : (box17503_11_gram424_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1)) = box17503_11_gram434_run0 := by decide +kernel

private theorem box17503_11_gram434_run : box17503_11_gram424_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1) = box17503_11_gram434_run0 :=
  box17503_11_gram434_run0_eq

private def box17503_11_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram434_run0 0 0 8 10 (-112041907122223) false).map Grid.toRows)
private def box17503_11_gram434_left : Option (Grid 11) := box17503_11_gram434_leftRows.map Grid.ofRows
private theorem box17503_11_gram434_left_eq : splitChild? row17503Orientation.signs box17503_11_gram434_run0 0 0 8 10 (-112041907122223) false = box17503_11_gram434_left := by decide +kernel

private def box17503_11_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram434_run0 0 0 8 10 (-112041907122223) true).map Grid.toRows)
private def box17503_11_gram434_right : Option (Grid 11) := box17503_11_gram434_rightRows.map Grid.ofRows
private theorem box17503_11_gram434_right_eq : splitChild? row17503Orientation.signs box17503_11_gram434_run0 0 0 8 10 (-112041907122223) true = box17503_11_gram434_right := by decide +kernel

private def box17503_11_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram434_left.bind (run row17503Orientation.signs 8 0x97a1a941904191a8a28584a140a1a081))).map Grid.toRows)
private def box17503_11_gram435_run0 : Option (Grid 11) := box17503_11_gram435_run0Rows.map Grid.ofRows
private theorem box17503_11_gram435_run0_eq : (box17503_11_gram434_left.bind (run row17503Orientation.signs 8 0x97a1a941904191a8a28584a140a1a081)) = box17503_11_gram435_run0 := by decide +kernel

private theorem box17503_11_gram435_run : box17503_11_gram434_left.bind (run row17503Orientation.signs 8 0x97a1a941904191a8a28584a140a1a081) = box17503_11_gram435_run0 :=
  box17503_11_gram435_run0_eq

private def box17503_11_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram435_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram435_left : Option (Grid 11) := box17503_11_gram435_leftRows.map Grid.ofRows
private theorem box17503_11_gram435_left_eq : splitChild? row17503Orientation.signs box17503_11_gram435_run0 0 0 1 8 (187267179800668) false = box17503_11_gram435_left := by decide +kernel

private def box17503_11_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram435_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram435_right : Option (Grid 11) := box17503_11_gram435_rightRows.map Grid.ofRows
private theorem box17503_11_gram435_right_eq : splitChild? row17503Orientation.signs box17503_11_gram435_run0 0 0 1 8 (187267179800668) true = box17503_11_gram435_right := by decide +kernel

private def box17503_11_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram435_left.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1438153a851a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram436_run0 : Option (Grid 11) := box17503_11_gram436_run0Rows.map Grid.ofRows
private theorem box17503_11_gram436_run0_eq : (box17503_11_gram435_left.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1438153a851a884a1a3819381a0818031)) = box17503_11_gram436_run0 := by decide +kernel

private def box17503_11_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram436_run0.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1))).map Grid.toRows)
private def box17503_11_gram436_run8 : Option (Grid 11) := box17503_11_gram436_run8Rows.map Grid.ofRows
private theorem box17503_11_gram436_run8_eq : (box17503_11_gram436_run0.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1)) = box17503_11_gram436_run8 := by decide +kernel

private def box17503_11_gram436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram436_run8.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453))).map Grid.toRows)
private def box17503_11_gram436_run16 : Option (Grid 11) := box17503_11_gram436_run16Rows.map Grid.ofRows
private theorem box17503_11_gram436_run16_eq : (box17503_11_gram436_run8.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453)) = box17503_11_gram436_run16 := by decide +kernel

private def box17503_11_gram436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram436_run16.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a8))).map Grid.toRows)
private def box17503_11_gram436_run24 : Option (Grid 11) := box17503_11_gram436_run24Rows.map Grid.ofRows
private theorem box17503_11_gram436_run24_eq : (box17503_11_gram436_run16.bind (run row17503Orientation.signs 8 0xa251425121a0a25121a0a25121a054a1a25151a8)) = box17503_11_gram436_run24 := by decide +kernel

private def box17503_11_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram436_run24.bind (run row17503Orientation.signs 2 0xa2514251))).map Grid.toRows)
private def box17503_11_gram436_run32 : Option (Grid 11) := box17503_11_gram436_run32Rows.map Grid.ofRows
private theorem box17503_11_gram436_run32_eq : (box17503_11_gram436_run24.bind (run row17503Orientation.signs 2 0xa2514251)) = box17503_11_gram436_run32 := by decide +kernel

private theorem box17503_11_gram436_run : box17503_11_gram435_left.bind (run row17503Orientation.signs 34 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1438153a851a884a1a3819381a0818031) = box17503_11_gram436_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1438153a851a884a1a3819381a0818031 box17503_11_gram436_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1 box17503_11_gram436_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453 box17503_11_gram436_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa251425121a0a25121a0a25121a054a1a25151a8 box17503_11_gram436_run24_eq (box17503_11_gram436_run32_eq))))

private def box17503_11_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram436_run32 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram436_left : Option (Grid 11) := box17503_11_gram436_leftRows.map Grid.ofRows
private theorem box17503_11_gram436_left_eq : splitChild? row17503Orientation.signs box17503_11_gram436_run32 0 0 1 10 (93327434065063) false = box17503_11_gram436_left := by decide +kernel

private def box17503_11_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram436_run32 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram436_right : Option (Grid 11) := box17503_11_gram436_rightRows.map Grid.ofRows
private theorem box17503_11_gram436_right_eq : splitChild? row17503Orientation.signs box17503_11_gram436_run32 0 0 1 10 (93327434065063) true = box17503_11_gram436_right := by decide +kernel

private def box17503_11_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram436_left.bind (run row17503Orientation.signs 8 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a897a175a184a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram437_run0 : Option (Grid 11) := box17503_11_gram437_run0Rows.map Grid.ofRows
private theorem box17503_11_gram437_run0_eq : (box17503_11_gram436_left.bind (run row17503Orientation.signs 8 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a897a175a184a1a381a081a251a94121a0)) = box17503_11_gram437_run0 := by decide +kernel

private def box17503_11_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram437_run0.bind (run row17503Orientation.signs 8 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a8))).map Grid.toRows)
private def box17503_11_gram437_run8 : Option (Grid 11) := box17503_11_gram437_run8Rows.map Grid.ofRows
private theorem box17503_11_gram437_run8_eq : (box17503_11_gram437_run0.bind (run row17503Orientation.signs 8 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a8)) = box17503_11_gram437_run8 := by decide +kernel

private def box17503_11_gram437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram437_run8.bind (run row17503Orientation.signs 8 0x82949284429342538243321021a94298927682a554a1))).map Grid.toRows)
private def box17503_11_gram437_run16 : Option (Grid 11) := box17503_11_gram437_run16Rows.map Grid.ofRows
private theorem box17503_11_gram437_run16_eq : (box17503_11_gram437_run8.bind (run row17503Orientation.signs 8 0x82949284429342538243321021a94298927682a554a1)) = box17503_11_gram437_run16 := by decide +kernel

private def box17503_11_gram437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram437_run16.bind (run row17503Orientation.signs 3 0x829492844293))).map Grid.toRows)
private def box17503_11_gram437_run24 : Option (Grid 11) := box17503_11_gram437_run24Rows.map Grid.ofRows
private theorem box17503_11_gram437_run24_eq : (box17503_11_gram437_run16.bind (run row17503Orientation.signs 3 0x829492844293)) = box17503_11_gram437_run24 := by decide +kernel

private theorem box17503_11_gram437_run : box17503_11_gram436_left.bind (run row17503Orientation.signs 27 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a897a175a184a1a381a081a251a94121a0) = box17503_11_gram437_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a897a175a184a1a381a081a251a94121a0 box17503_11_gram437_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a8 box17503_11_gram437_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x82949284429342538243321021a94298927682a554a1 box17503_11_gram437_run16_eq (box17503_11_gram437_run24_eq)))

def box17503_11_gram437 : Tree 11 := .close 27 0x82949284429342538243321021a94298927682a554a192a142a14381a251725121a053a851a897a175a184a1a381a081a251a94121a0
private theorem box17503_11_gram437_checked : box17503_11_gram437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram436_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram437_run (by decide +kernel)

private def box17503_11_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram436_right.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a053a891a851a891a484a174a1a381a081))).map Grid.toRows)
private def box17503_11_gram438_run0 : Option (Grid 11) := box17503_11_gram438_run0Rows.map Grid.ofRows
private theorem box17503_11_gram438_run0_eq : (box17503_11_gram436_right.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a053a891a851a891a484a174a1a381a081)) = box17503_11_gram438_run0 := by decide +kernel

private def box17503_11_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run0.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a0))).map Grid.toRows)
private def box17503_11_gram438_run8 : Option (Grid 11) := box17503_11_gram438_run8Rows.map Grid.ofRows
private theorem box17503_11_gram438_run8_eq : (box17503_11_gram438_run0.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a0)) = box17503_11_gram438_run8 := by decide +kernel

private def box17503_11_gram438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run8.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a0))).map Grid.toRows)
private def box17503_11_gram438_run16 : Option (Grid 11) := box17503_11_gram438_run16Rows.map Grid.ofRows
private theorem box17503_11_gram438_run16_eq : (box17503_11_gram438_run8.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a0)) = box17503_11_gram438_run16 := by decide +kernel

private def box17503_11_gram438_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run16.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0))).map Grid.toRows)
private def box17503_11_gram438_run24 : Option (Grid 11) := box17503_11_gram438_run24Rows.map Grid.ofRows
private theorem box17503_11_gram438_run24_eq : (box17503_11_gram438_run16.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0)) = box17503_11_gram438_run24 := by decide +kernel

private def box17503_11_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run24.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a2858243))).map Grid.toRows)
private def box17503_11_gram438_run32 : Option (Grid 11) := box17503_11_gram438_run32Rows.map Grid.ofRows
private theorem box17503_11_gram438_run32_eq : (box17503_11_gram438_run24.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a2858243)) = box17503_11_gram438_run32 := by decide +kernel

private def box17503_11_gram438_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run32.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296))).map Grid.toRows)
private def box17503_11_gram438_run40 : Option (Grid 11) := box17503_11_gram438_run40Rows.map Grid.ofRows
private theorem box17503_11_gram438_run40_eq : (box17503_11_gram438_run32.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296)) = box17503_11_gram438_run40 := by decide +kernel

private def box17503_11_gram438_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run40.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a032107296))).map Grid.toRows)
private def box17503_11_gram438_run48 : Option (Grid 11) := box17503_11_gram438_run48Rows.map Grid.ofRows
private theorem box17503_11_gram438_run48_eq : (box17503_11_gram438_run40.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a032107296)) = box17503_11_gram438_run48 := by decide +kernel

private def box17503_11_gram438_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run48.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276))).map Grid.toRows)
private def box17503_11_gram438_run56 : Option (Grid 11) := box17503_11_gram438_run56Rows.map Grid.ofRows
private theorem box17503_11_gram438_run56_eq : (box17503_11_gram438_run48.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276)) = box17503_11_gram438_run56 := by decide +kernel

private def box17503_11_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run56.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276))).map Grid.toRows)
private def box17503_11_gram438_run64 : Option (Grid 11) := box17503_11_gram438_run64Rows.map Grid.ofRows
private theorem box17503_11_gram438_run64_eq : (box17503_11_gram438_run56.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276)) = box17503_11_gram438_run64 := by decide +kernel

private def box17503_11_gram438_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run64.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276))).map Grid.toRows)
private def box17503_11_gram438_run72 : Option (Grid 11) := box17503_11_gram438_run72Rows.map Grid.ofRows
private theorem box17503_11_gram438_run72_eq : (box17503_11_gram438_run64.bind (run row17503Orientation.signs 8 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276)) = box17503_11_gram438_run72 := by decide +kernel

private def box17503_11_gram438_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_run72.bind (run row17503Orientation.signs 7 0x32a87296927682a5a285824392a1))).map Grid.toRows)
private def box17503_11_gram438_run80 : Option (Grid 11) := box17503_11_gram438_run80Rows.map Grid.ofRows
private theorem box17503_11_gram438_run80_eq : (box17503_11_gram438_run72.bind (run row17503Orientation.signs 7 0x32a87296927682a5a285824392a1)) = box17503_11_gram438_run80 := by decide +kernel

private theorem box17503_11_gram438_run : box17503_11_gram436_right.bind (run row17503Orientation.signs 87 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a053a891a851a891a484a174a1a381a081) = box17503_11_gram438_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a053a891a851a891a484a174a1a381a081 box17503_11_gram438_run0_eq (run_from_eq row17503Orientation.signs 8 71 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a0 box17503_11_gram438_run8_eq (run_from_eq row17503Orientation.signs 8 63 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a0 box17503_11_gram438_run16_eq (run_from_eq row17503Orientation.signs 8 55 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0 box17503_11_gram438_run24_eq (run_from_eq row17503Orientation.signs 8 47 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a2858243 box17503_11_gram438_run32_eq (run_from_eq row17503Orientation.signs 8 39 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296 box17503_11_gram438_run40_eq (run_from_eq row17503Orientation.signs 8 31 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a032107296 box17503_11_gram438_run48_eq (run_from_eq row17503Orientation.signs 8 23 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276 box17503_11_gram438_run56_eq (run_from_eq row17503Orientation.signs 8 15 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276 box17503_11_gram438_run64_eq (run_from_eq row17503Orientation.signs 8 7 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276 box17503_11_gram438_run72_eq (box17503_11_gram438_run80_eq))))))))))

private def box17503_11_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram438_run80 0 0 8 10 (-118280064807943) false).map Grid.toRows)
private def box17503_11_gram438_left : Option (Grid 11) := box17503_11_gram438_leftRows.map Grid.ofRows
private theorem box17503_11_gram438_left_eq : splitChild? row17503Orientation.signs box17503_11_gram438_run80 0 0 8 10 (-118280064807943) false = box17503_11_gram438_left := by decide +kernel

private def box17503_11_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram438_run80 0 0 8 10 (-118280064807943) true).map Grid.toRows)
private def box17503_11_gram438_right : Option (Grid 11) := box17503_11_gram438_rightRows.map Grid.ofRows
private theorem box17503_11_gram438_right_eq : splitChild? row17503Orientation.signs box17503_11_gram438_run80 0 0 8 10 (-118280064807943) true = box17503_11_gram438_right := by decide +kernel

private def box17503_11_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a271a251725121303210))).map Grid.toRows)
private def box17503_11_gram439_run0 : Option (Grid 11) := box17503_11_gram439_run0Rows.map Grid.ofRows
private theorem box17503_11_gram439_run0_eq : (box17503_11_gram438_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a271a251725121303210)) = box17503_11_gram439_run0 := by decide +kernel

private def box17503_11_gram439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram439_run0.bind (run row17503Orientation.signs 4 0x21766194645391a2))).map Grid.toRows)
private def box17503_11_gram439_run8 : Option (Grid 11) := box17503_11_gram439_run8Rows.map Grid.ofRows
private theorem box17503_11_gram439_run8_eq : (box17503_11_gram439_run0.bind (run row17503Orientation.signs 4 0x21766194645391a2)) = box17503_11_gram439_run8 := by decide +kernel

private theorem box17503_11_gram439_run : box17503_11_gram438_left.bind (run row17503Orientation.signs 12 0x21766194645391a26592637292a1a271a251725121303210) = box17503_11_gram439_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21766194645391a26592637292a1a271a251725121303210 box17503_11_gram439_run0_eq (box17503_11_gram439_run8_eq)

def box17503_11_gram439 : Tree 11 := .close 12 0x21766194645391a26592637292a1a271a251725121303210
private theorem box17503_11_gram439_checked : box17503_11_gram439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram438_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram439_run (by decide +kernel)

private def box17503_11_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram438_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a271a251725121303210))).map Grid.toRows)
private def box17503_11_gram440_run0 : Option (Grid 11) := box17503_11_gram440_run0Rows.map Grid.ofRows
private theorem box17503_11_gram440_run0_eq : (box17503_11_gram438_right.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a271a251725121303210)) = box17503_11_gram440_run0 := by decide +kernel

private def box17503_11_gram440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram440_run0.bind (run row17503Orientation.signs 4 0x21766194645391a2))).map Grid.toRows)
private def box17503_11_gram440_run8 : Option (Grid 11) := box17503_11_gram440_run8Rows.map Grid.ofRows
private theorem box17503_11_gram440_run8_eq : (box17503_11_gram440_run0.bind (run row17503Orientation.signs 4 0x21766194645391a2)) = box17503_11_gram440_run8 := by decide +kernel

private theorem box17503_11_gram440_run : box17503_11_gram438_right.bind (run row17503Orientation.signs 12 0x21766194645391a26592637292a1a271a251725121303210) = box17503_11_gram440_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x21766194645391a26592637292a1a271a251725121303210 box17503_11_gram440_run0_eq (box17503_11_gram440_run8_eq)

def box17503_11_gram440 : Tree 11 := .close 12 0x21766194645391a26592637292a1a271a251725121303210
private theorem box17503_11_gram440_checked : box17503_11_gram440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram438_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram440_run (by decide +kernel)

def box17503_11_gram438 : Tree 11 := .split 87 0x32a87296927682a5a285824392a142a1a271725121a03210729692764276a285824392a142a121a0321072964276a285824392a142a121a0321072964276a285824392a142a1725121a0321072964276a285824392a142a121a032107296a285824392a142a121a04276a285824332107296427692a142a1a251725121a0729692a1a25121a0a251a041403121a064a997a175a154a14381a251a94121a053a891a851a891a484a174a1a381a081 8 10 (-118280064807943) box17503_11_gram439 box17503_11_gram440
private theorem box17503_11_gram438_checked : box17503_11_gram438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram436_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram438_run box17503_11_gram438_left_eq box17503_11_gram438_right_eq box17503_11_gram439_checked box17503_11_gram440_checked

def box17503_11_gram436 : Tree 11 := .split 34 0xa251425121a0a25121a0a25121a054a1a25151a85198954354a15198954354a151987453954375a154a1a04140315198954354a1438153a851a884a1a3819381a0818031 1 10 (93327434065063) box17503_11_gram437 box17503_11_gram438
private theorem box17503_11_gram436_checked : box17503_11_gram436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram435_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram436_run box17503_11_gram436_left_eq box17503_11_gram436_right_eq box17503_11_gram437_checked box17503_11_gram438_checked

private def box17503_11_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram435_right.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a8748387a184a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_11_gram441_run0 : Option (Grid 11) := box17503_11_gram441_run0Rows.map Grid.ofRows
private theorem box17503_11_gram441_run0_eq : (box17503_11_gram435_right.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a8748387a184a1a38193814381a08184318031)) = box17503_11_gram441_run0 := by decide +kernel

private def box17503_11_gram441_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a87483))).map Grid.toRows)
private def box17503_11_gram441_run8 : Option (Grid 11) := box17503_11_gram441_run8Rows.map Grid.ofRows
private theorem box17503_11_gram441_run8_eq : (box17503_11_gram441_run0.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a87483)) = box17503_11_gram441_run8 := by decide +kernel

private def box17503_11_gram441_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a1))).map Grid.toRows)
private def box17503_11_gram441_run16 : Option (Grid 11) := box17503_11_gram441_run16Rows.map Grid.ofRows
private theorem box17503_11_gram441_run16_eq : (box17503_11_gram441_run8.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a1)) = box17503_11_gram441_run16 := by decide +kernel

private def box17503_11_gram441_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251))).map Grid.toRows)
private def box17503_11_gram441_run24 : Option (Grid 11) := box17503_11_gram441_run24Rows.map Grid.ofRows
private theorem box17503_11_gram441_run24_eq : (box17503_11_gram441_run16.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251)) = box17503_11_gram441_run24 := by decide +kernel

private def box17503_11_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a2858231))).map Grid.toRows)
private def box17503_11_gram441_run32 : Option (Grid 11) := box17503_11_gram441_run32Rows.map Grid.ofRows
private theorem box17503_11_gram441_run32_eq : (box17503_11_gram441_run24.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a2858231)) = box17503_11_gram441_run32 := by decide +kernel

private def box17503_11_gram441_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a142767296))).map Grid.toRows)
private def box17503_11_gram441_run40 : Option (Grid 11) := box17503_11_gram441_run40Rows.map Grid.ofRows
private theorem box17503_11_gram441_run40_eq : (box17503_11_gram441_run32.bind (run row17503Orientation.signs 8 0x4276a285824372a142a1a285824342a142767296)) = box17503_11_gram441_run40 := by decide +kernel

private def box17503_11_gram441_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_run40.bind (run row17503Orientation.signs 2 0x4276a285))).map Grid.toRows)
private def box17503_11_gram441_run48 : Option (Grid 11) := box17503_11_gram441_run48Rows.map Grid.ofRows
private theorem box17503_11_gram441_run48_eq : (box17503_11_gram441_run40.bind (run row17503Orientation.signs 2 0x4276a285)) = box17503_11_gram441_run48 := by decide +kernel

private theorem box17503_11_gram441_run : box17503_11_gram435_right.bind (run row17503Orientation.signs 50 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a8748387a184a1a38193814381a08184318031) = box17503_11_gram441_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a8748387a184a1a38193814381a08184318031 box17503_11_gram441_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a87483 box17503_11_gram441_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a1 box17503_11_gram441_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251 box17503_11_gram441_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a2858231 box17503_11_gram441_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x4276a285824372a142a1a285824342a142767296 box17503_11_gram441_run40_eq (box17503_11_gram441_run48_eq))))))

private def box17503_11_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram441_run48 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram441_left : Option (Grid 11) := box17503_11_gram441_leftRows.map Grid.ofRows
private theorem box17503_11_gram441_left_eq : splitChild? row17503Orientation.signs box17503_11_gram441_run48 0 0 1 10 (93327434065063) false = box17503_11_gram441_left := by decide +kernel

private def box17503_11_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram441_run48 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram441_right : Option (Grid 11) := box17503_11_gram441_rightRows.map Grid.ofRows
private theorem box17503_11_gram441_right_eq : splitChild? row17503Orientation.signs box17503_11_gram441_run48 0 0 1 10 (93327434065063) true = box17503_11_gram441_right := by decide +kernel

private def box17503_11_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_left.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a170a140a1a381a941a341a04121a0a210))).map Grid.toRows)
private def box17503_11_gram442_run0 : Option (Grid 11) := box17503_11_gram442_run0Rows.map Grid.ofRows
private theorem box17503_11_gram442_run0_eq : (box17503_11_gram441_left.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a170a140a1a381a941a341a04121a0a210)) = box17503_11_gram442_run0 := by decide +kernel

private def box17503_11_gram442_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram442_run0.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a1))).map Grid.toRows)
private def box17503_11_gram442_run8 : Option (Grid 11) := box17503_11_gram442_run8Rows.map Grid.ofRows
private theorem box17503_11_gram442_run8_eq : (box17503_11_gram442_run0.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a1)) = box17503_11_gram442_run8 := by decide +kernel

private def box17503_11_gram442_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram442_run8.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a285))).map Grid.toRows)
private def box17503_11_gram442_run16 : Option (Grid 11) := box17503_11_gram442_run16Rows.map Grid.ofRows
private theorem box17503_11_gram442_run16_eq : (box17503_11_gram442_run8.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a285)) = box17503_11_gram442_run16 := by decide +kernel

private def box17503_11_gram442_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram442_run16.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1))).map Grid.toRows)
private def box17503_11_gram442_run24 : Option (Grid 11) := box17503_11_gram442_run24Rows.map Grid.ofRows
private theorem box17503_11_gram442_run24_eq : (box17503_11_gram442_run16.bind (run row17503Orientation.signs 8 0x6094645365926092637290726072976254a192a172a1)) = box17503_11_gram442_run24 := by decide +kernel

private def box17503_11_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram442_run24.bind (run row17503Orientation.signs 3 0x609464536592))).map Grid.toRows)
private def box17503_11_gram442_run32 : Option (Grid 11) := box17503_11_gram442_run32Rows.map Grid.ofRows
private theorem box17503_11_gram442_run32_eq : (box17503_11_gram442_run24.bind (run row17503Orientation.signs 3 0x609464536592)) = box17503_11_gram442_run32 := by decide +kernel

private theorem box17503_11_gram442_run : box17503_11_gram441_left.bind (run row17503Orientation.signs 35 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a170a140a1a381a941a341a04121a0a210) = box17503_11_gram442_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a170a140a1a381a941a341a04121a0a210 box17503_11_gram442_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a1 box17503_11_gram442_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a285 box17503_11_gram442_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x6094645365926092637290726072976254a192a172a1 box17503_11_gram442_run24_eq (box17503_11_gram442_run32_eq))))

def box17503_11_gram442 : Tree 11 := .close 35 0x6094645365926092637290726072976254a192a172a1a271213032a851a87296927682a5a28590847083824397a184a192a172a142a170a140a1a381a941a341a04121a0a210
private theorem box17503_11_gram442_checked : box17503_11_gram442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram441_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram442_run (by decide +kernel)

private def box17503_11_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram441_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28597a192a172a1a9418231a32121a0a210a28591a4a081823121a0))).map Grid.toRows)
private def box17503_11_gram443_run0 : Option (Grid 11) := box17503_11_gram443_run0Rows.map Grid.ofRows
private theorem box17503_11_gram443_run0_eq : (box17503_11_gram441_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28597a192a172a1a9418231a32121a0a210a28591a4a081823121a0)) = box17503_11_gram443_run0 := by decide +kernel

private def box17503_11_gram443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram443_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28597a192a172a1a9418231))).map Grid.toRows)
private def box17503_11_gram443_run8 : Option (Grid 11) := box17503_11_gram443_run8Rows.map Grid.ofRows
private theorem box17503_11_gram443_run8_eq : (box17503_11_gram443_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a28597a192a172a1a9418231)) = box17503_11_gram443_run8 := by decide +kernel

private def box17503_11_gram443_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram443_run8.bind (run row17503Orientation.signs 5 0x321021a932a821a77296))).map Grid.toRows)
private def box17503_11_gram443_run16 : Option (Grid 11) := box17503_11_gram443_run16Rows.map Grid.ofRows
private theorem box17503_11_gram443_run16_eq : (box17503_11_gram443_run8.bind (run row17503Orientation.signs 5 0x321021a932a821a77296)) = box17503_11_gram443_run16 := by decide +kernel

private theorem box17503_11_gram443_run : box17503_11_gram441_right.bind (run row17503Orientation.signs 21 0x321021a932a821a77296927682a5a28597a192a172a1a9418231a32121a0a210a28591a4a081823121a0) = box17503_11_gram443_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x321021a932a821a77296927682a5a28597a192a172a1a9418231a32121a0a210a28591a4a081823121a0 box17503_11_gram443_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a821a77296927682a5a28597a192a172a1a9418231 box17503_11_gram443_run8_eq (box17503_11_gram443_run16_eq))

def box17503_11_gram443 : Tree 11 := .close 21 0x321021a932a821a77296927682a5a28597a192a172a1a9418231a32121a0a210a28591a4a081823121a0
private theorem box17503_11_gram443_checked : box17503_11_gram443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram441_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram443_run (by decide +kernel)

def box17503_11_gram441 : Tree 11 := .split 50 0x4276a285824372a142a1a285824342a14276729692a172a1a2858231321021a0a285823142a021a03210a285823121a03210a251a041403121a064a95198954374a154a14381a941a041403153a891a851a8748387a184a1a38193814381a08184318031 1 10 (93327434065063) box17503_11_gram442 box17503_11_gram443
private theorem box17503_11_gram441_checked : box17503_11_gram441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram435_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram441_run box17503_11_gram441_left_eq box17503_11_gram441_right_eq box17503_11_gram442_checked box17503_11_gram443_checked

def box17503_11_gram435 : Tree 11 := .split 8 0x97a1a941904191a8a28584a140a1a081 1 8 (187267179800668) box17503_11_gram436 box17503_11_gram441
private theorem box17503_11_gram435_checked : box17503_11_gram435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram434_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram435_run box17503_11_gram435_left_eq box17503_11_gram435_right_eq box17503_11_gram436_checked box17503_11_gram441_checked

private def box17503_11_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram434_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram444_run0 : Option (Grid 11) := box17503_11_gram444_run0Rows.map Grid.ofRows
private theorem box17503_11_gram444_run0_eq : (box17503_11_gram434_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram444_run0 := by decide +kernel

private theorem box17503_11_gram444_run : box17503_11_gram434_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram444_run0 :=
  box17503_11_gram444_run0_eq

private def box17503_11_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram444_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram444_left : Option (Grid 11) := box17503_11_gram444_leftRows.map Grid.ofRows
private theorem box17503_11_gram444_left_eq : splitChild? row17503Orientation.signs box17503_11_gram444_run0 0 0 1 8 (187267179800668) false = box17503_11_gram444_left := by decide +kernel

private def box17503_11_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram444_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram444_right : Option (Grid 11) := box17503_11_gram444_rightRows.map Grid.ofRows
private theorem box17503_11_gram444_right_eq : splitChild? row17503Orientation.signs box17503_11_gram444_run0 0 0 1 8 (187267179800668) true = box17503_11_gram444_right := by decide +kernel

private def box17503_11_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram444_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram445_run0 : Option (Grid 11) := box17503_11_gram445_run0Rows.map Grid.ofRows
private theorem box17503_11_gram445_run0_eq : (box17503_11_gram444_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram445_run0 := by decide +kernel

private theorem box17503_11_gram445_run : box17503_11_gram444_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram445_run0 :=
  box17503_11_gram445_run0_eq

private def box17503_11_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram445_run0 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram445_left : Option (Grid 11) := box17503_11_gram445_leftRows.map Grid.ofRows
private theorem box17503_11_gram445_left_eq : splitChild? row17503Orientation.signs box17503_11_gram445_run0 0 0 1 10 (93327434065063) false = box17503_11_gram445_left := by decide +kernel

private def box17503_11_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram445_run0 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram445_right : Option (Grid 11) := box17503_11_gram445_rightRows.map Grid.ofRows
private theorem box17503_11_gram445_right_eq : splitChild? row17503Orientation.signs box17503_11_gram445_run0 0 0 1 10 (93327434065063) true = box17503_11_gram445_right := by decide +kernel

private def box17503_11_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram445_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0729697a175a192a1a251a941215051a850a8918484a1a081))).map Grid.toRows)
private def box17503_11_gram446_run0 : Option (Grid 11) := box17503_11_gram446_run0Rows.map Grid.ofRows
private theorem box17503_11_gram446_run0_eq : (box17503_11_gram445_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0729697a175a192a1a251a941215051a850a8918484a1a081)) = box17503_11_gram446_run0 := by decide +kernel

private def box17503_11_gram446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram446_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0729697a175a192a1))).map Grid.toRows)
private def box17503_11_gram446_run8 : Option (Grid 11) := box17503_11_gram446_run8Rows.map Grid.ofRows
private theorem box17503_11_gram446_run8_eq : (box17503_11_gram446_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a251725121a0729697a175a192a1)) = box17503_11_gram446_run8 := by decide +kernel

private def box17503_11_gram446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram446_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762))).map Grid.toRows)
private def box17503_11_gram446_run16 : Option (Grid 11) := box17503_11_gram446_run16Rows.map Grid.ofRows
private theorem box17503_11_gram446_run16_eq : (box17503_11_gram446_run8.bind (run row17503Orientation.signs 5 0x21a72197729692769762)) = box17503_11_gram446_run16 := by decide +kernel

private theorem box17503_11_gram446_run : box17503_11_gram445_left.bind (run row17503Orientation.signs 21 0x21a7219772969276976292a1a251725121a0729697a175a192a1a251a941215051a850a8918484a1a081) = box17503_11_gram446_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276976292a1a251725121a0729697a175a192a1a251a941215051a850a8918484a1a081 box17503_11_gram446_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276976292a1a251725121a0729697a175a192a1 box17503_11_gram446_run8_eq (box17503_11_gram446_run16_eq))

def box17503_11_gram446 : Tree 11 := .close 21 0x21a7219772969276976292a1a251725121a0729697a175a192a1a251a941215051a850a8918484a1a081
private theorem box17503_11_gram446_checked : box17503_11_gram446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram445_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram446_run (by decide +kernel)

private def box17503_11_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram445_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081))).map Grid.toRows)
private def box17503_11_gram447_run0 : Option (Grid 11) := box17503_11_gram447_run0Rows.map Grid.ofRows
private theorem box17503_11_gram447_run0_eq : (box17503_11_gram445_right.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081)) = box17503_11_gram447_run0 := by decide +kernel

private def box17503_11_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram447_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a097a175a1a251a941))).map Grid.toRows)
private def box17503_11_gram447_run8 : Option (Grid 11) := box17503_11_gram447_run8Rows.map Grid.ofRows
private theorem box17503_11_gram447_run8_eq : (box17503_11_gram447_run0.bind (run row17503Orientation.signs 8 0xa25121a05120a21021a99276a251725121a097a175a1a251a941)) = box17503_11_gram447_run8 := by decide +kernel

private def box17503_11_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram447_run8.bind (run row17503Orientation.signs 5 0xa25121a05120a21021a9))).map Grid.toRows)
private def box17503_11_gram447_run16 : Option (Grid 11) := box17503_11_gram447_run16Rows.map Grid.ofRows
private theorem box17503_11_gram447_run16_eq : (box17503_11_gram447_run8.bind (run row17503Orientation.signs 5 0xa25121a05120a21021a9)) = box17503_11_gram447_run16 := by decide +kernel

private theorem box17503_11_gram447_run : box17503_11_gram445_right.bind (run row17503Orientation.signs 21 0xa25121a05120a21021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081) = box17503_11_gram447_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a05120a21021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081 box17503_11_gram447_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a05120a21021a99276a251725121a097a175a1a251a941 box17503_11_gram447_run8_eq (box17503_11_gram447_run16_eq))

def box17503_11_gram447 : Tree 11 := .close 21 0xa25121a05120a21021a99276a251725121a097a175a1a251a941215091a851a850a851a4918484a1a081
private theorem box17503_11_gram447_checked : box17503_11_gram447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram445_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram447_run (by decide +kernel)

def box17503_11_gram445 : Tree 11 := .split 1 0x8031 1 10 (93327434065063) box17503_11_gram446 box17503_11_gram447
private theorem box17503_11_gram445_checked : box17503_11_gram445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram444_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram445_run box17503_11_gram445_left_eq box17503_11_gram445_right_eq box17503_11_gram446_checked box17503_11_gram447_checked

private def box17503_11_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram444_right.bind (run row17503Orientation.signs 8 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a891a851a884a140a1a381a08184318031))).map Grid.toRows)
private def box17503_11_gram448_run0 : Option (Grid 11) := box17503_11_gram448_run0Rows.map Grid.ofRows
private theorem box17503_11_gram448_run0_eq : (box17503_11_gram444_right.bind (run row17503Orientation.signs 8 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a891a851a884a140a1a381a08184318031)) = box17503_11_gram448_run0 := by decide +kernel

private def box17503_11_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram448_run0.bind (run row17503Orientation.signs 8 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a8))).map Grid.toRows)
private def box17503_11_gram448_run8 : Option (Grid 11) := box17503_11_gram448_run8Rows.map Grid.ofRows
private theorem box17503_11_gram448_run8_eq : (box17503_11_gram448_run0.bind (run row17503Orientation.signs 8 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a8)) = box17503_11_gram448_run8 := by decide +kernel

private def box17503_11_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram448_run8.bind (run row17503Orientation.signs 8 0x95a8954354a174515198954375a154a14031))).map Grid.toRows)
private def box17503_11_gram448_run16 : Option (Grid 11) := box17503_11_gram448_run16Rows.map Grid.ofRows
private theorem box17503_11_gram448_run16_eq : (box17503_11_gram448_run8.bind (run row17503Orientation.signs 8 0x95a8954354a174515198954375a154a14031)) = box17503_11_gram448_run16 := by decide +kernel

private def box17503_11_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram448_run16.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_11_gram448_run24 : Option (Grid 11) := box17503_11_gram448_run24Rows.map Grid.ofRows
private theorem box17503_11_gram448_run24_eq : (box17503_11_gram448_run16.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_11_gram448_run24 := by decide +kernel

private theorem box17503_11_gram448_run : box17503_11_gram444_right.bind (run row17503Orientation.signs 25 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a891a851a884a140a1a381a08184318031) = box17503_11_gram448_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a891a851a884a140a1a381a08184318031 box17503_11_gram448_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a8 box17503_11_gram448_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x95a8954354a174515198954375a154a14031 box17503_11_gram448_run16_eq (box17503_11_gram448_run24_eq)))

private def box17503_11_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram448_run24 0 0 1 10 (93327434065063) false).map Grid.toRows)
private def box17503_11_gram448_left : Option (Grid 11) := box17503_11_gram448_leftRows.map Grid.ofRows
private theorem box17503_11_gram448_left_eq : splitChild? row17503Orientation.signs box17503_11_gram448_run24 0 0 1 10 (93327434065063) false = box17503_11_gram448_left := by decide +kernel

private def box17503_11_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram448_run24 0 0 1 10 (93327434065063) true).map Grid.toRows)
private def box17503_11_gram448_right : Option (Grid 11) := box17503_11_gram448_rightRows.map Grid.ofRows
private theorem box17503_11_gram448_right_eq : splitChild? row17503Orientation.signs box17503_11_gram448_run24 0 0 1 10 (93327434065063) true = box17503_11_gram448_right := by decide +kernel

private def box17503_11_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram448_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a850a864a797a184a174a140a1a941a041))).map Grid.toRows)
private def box17503_11_gram449_run0 : Option (Grid 11) := box17503_11_gram449_run0Rows.map Grid.ofRows
private theorem box17503_11_gram449_run0_eq : (box17503_11_gram448_left.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a850a864a797a184a174a140a1a941a041)) = box17503_11_gram449_run0 := by decide +kernel

private def box17503_11_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a8))).map Grid.toRows)
private def box17503_11_gram449_run8 : Option (Grid 11) := box17503_11_gram449_run8Rows.map Grid.ofRows
private theorem box17503_11_gram449_run8_eq : (box17503_11_gram449_run0.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a8)) = box17503_11_gram449_run8 := by decide +kernel

private def box17503_11_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a0414031))).map Grid.toRows)
private def box17503_11_gram449_run16 : Option (Grid 11) := box17503_11_gram449_run16Rows.map Grid.ofRows
private theorem box17503_11_gram449_run16_eq : (box17503_11_gram449_run8.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a0414031)) = box17503_11_gram449_run16 := by decide +kernel

private def box17503_11_gram449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a0))).map Grid.toRows)
private def box17503_11_gram449_run24 : Option (Grid 11) := box17503_11_gram449_run24Rows.map Grid.ofRows
private theorem box17503_11_gram449_run24_eq : (box17503_11_gram449_run16.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a0)) = box17503_11_gram449_run24 := by decide +kernel

private def box17503_11_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run24.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a0938032107296))).map Grid.toRows)
private def box17503_11_gram449_run32 : Option (Grid 11) := box17503_11_gram449_run32Rows.map Grid.ofRows
private theorem box17503_11_gram449_run32_eq : (box17503_11_gram449_run24.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a0938032107296)) = box17503_11_gram449_run32 := by decide +kernel

private def box17503_11_gram449_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run32.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271))).map Grid.toRows)
private def box17503_11_gram449_run40 : Option (Grid 11) := box17503_11_gram449_run40Rows.map Grid.ofRows
private theorem box17503_11_gram449_run40_eq : (box17503_11_gram449_run32.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271)) = box17503_11_gram449_run40 := by decide +kernel

private def box17503_11_gram449_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run40.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a2518490938021303210))).map Grid.toRows)
private def box17503_11_gram449_run48 : Option (Grid 11) := box17503_11_gram449_run48Rows.map Grid.ofRows
private theorem box17503_11_gram449_run48_eq : (box17503_11_gram449_run40.bind (run row17503Orientation.signs 8 0x21a77296a28521a4928482544293824342a14381a271a2518490938021303210)) = box17503_11_gram449_run48 := by decide +kernel

private def box17503_11_gram449_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram449_run48.bind (run row17503Orientation.signs 8 0x21a77296a28521a49284825442938243))).map Grid.toRows)
private def box17503_11_gram449_run56 : Option (Grid 11) := box17503_11_gram449_run56Rows.map Grid.ofRows
private theorem box17503_11_gram449_run56_eq : (box17503_11_gram449_run48.bind (run row17503Orientation.signs 8 0x21a77296a28521a49284825442938243)) = box17503_11_gram449_run56 := by decide +kernel

private theorem box17503_11_gram449_run : box17503_11_gram448_left.bind (run row17503Orientation.signs 64 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a850a864a797a184a174a140a1a941a041) = box17503_11_gram449_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a850a864a797a184a174a140a1a941a041 box17503_11_gram449_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a8 box17503_11_gram449_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a0414031 box17503_11_gram449_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a0 box17503_11_gram449_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a0938032107296 box17503_11_gram449_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271 box17503_11_gram449_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28521a4928482544293824342a14381a271a2518490938021303210 box17503_11_gram449_run48_eq (box17503_11_gram449_run56_eq)))))))

def box17503_11_gram449 : Tree 11 := .close 64 0x21a77296a28521a4928482544293824342a14381a271a25184909380213032104298927682a53294905292a142a1a271a25172518231502121a093803210729642969276905292a1a2517251502121a050a892769084a25172514251a041403121a075a154a14381a251215095a851a850a864a797a184a174a140a1a941a041
private theorem box17503_11_gram449_checked : box17503_11_gram449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram448_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram449_run (by decide +kernel)

private def box17503_11_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram448_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403121a097a175a14381a25151a8519891a484a1a081))).map Grid.toRows)
private def box17503_11_gram450_run0 : Option (Grid 11) := box17503_11_gram450_run0Rows.map Grid.ofRows
private theorem box17503_11_gram450_run0_eq : (box17503_11_gram448_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403121a097a175a14381a25151a8519891a484a1a081)) = box17503_11_gram450_run0 := by decide +kernel

private def box17503_11_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram450_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403121a097a1))).map Grid.toRows)
private def box17503_11_gram450_run8 : Option (Grid 11) := box17503_11_gram450_run8Rows.map Grid.ofRows
private theorem box17503_11_gram450_run8_eq : (box17503_11_gram450_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a251a041403121a097a1)) = box17503_11_gram450_run8 := by decide +kernel

private def box17503_11_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram450_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_11_gram450_run16 : Option (Grid 11) := box17503_11_gram450_run16Rows.map Grid.ofRows
private theorem box17503_11_gram450_run16_eq : (box17503_11_gram450_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_11_gram450_run16 := by decide +kernel

private theorem box17503_11_gram450_run : box17503_11_gram448_right.bind (run row17503Orientation.signs 17 0xa25121a0a25121a0a251a041403121a097a175a14381a25151a8519891a484a1a081) = box17503_11_gram450_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a251a041403121a097a175a14381a25151a8519891a484a1a081 box17503_11_gram450_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a251a041403121a097a1 box17503_11_gram450_run8_eq (box17503_11_gram450_run16_eq))

private def box17503_11_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram450_run16 0 0 8 10 (-105803749436503) false).map Grid.toRows)
private def box17503_11_gram450_left : Option (Grid 11) := box17503_11_gram450_leftRows.map Grid.ofRows
private theorem box17503_11_gram450_left_eq : splitChild? row17503Orientation.signs box17503_11_gram450_run16 0 0 8 10 (-105803749436503) false = box17503_11_gram450_left := by decide +kernel

private def box17503_11_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram450_run16 0 0 8 10 (-105803749436503) true).map Grid.toRows)
private def box17503_11_gram450_right : Option (Grid 11) := box17503_11_gram450_rightRows.map Grid.ofRows
private theorem box17503_11_gram450_right_eq : splitChild? row17503Orientation.signs box17503_11_gram450_run16 0 0 8 10 (-105803749436503) true = box17503_11_gram450_right := by decide +kernel

private def box17503_11_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram450_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a25172513251a94121a053a891a851a8a381a081))).map Grid.toRows)
private def box17503_11_gram451_run0 : Option (Grid 11) := box17503_11_gram451_run0Rows.map Grid.ofRows
private theorem box17503_11_gram451_run0_eq : (box17503_11_gram450_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a25172513251a94121a053a891a851a8a381a081)) = box17503_11_gram451_run0 := by decide +kernel

private def box17503_11_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram451_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a2517251))).map Grid.toRows)
private def box17503_11_gram451_run8 : Option (Grid 11) := box17503_11_gram451_run8Rows.map Grid.ofRows
private theorem box17503_11_gram451_run8_eq : (box17503_11_gram451_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a2517251)) = box17503_11_gram451_run8 := by decide +kernel

private def box17503_11_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram451_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2714351a251725142512130))).map Grid.toRows)
private def box17503_11_gram451_run16 : Option (Grid 11) := box17503_11_gram451_run16Rows.map Grid.ofRows
private theorem box17503_11_gram451_run16_eq : (box17503_11_gram451_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a1a2714351a251725142512130)) = box17503_11_gram451_run16 := by decide +kernel

private def box17503_11_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram451_run16.bind (run row17503Orientation.signs 5 0x42969276645365926372))).map Grid.toRows)
private def box17503_11_gram451_run24 : Option (Grid 11) := box17503_11_gram451_run24Rows.map Grid.ofRows
private theorem box17503_11_gram451_run24_eq : (box17503_11_gram451_run16.bind (run row17503Orientation.signs 5 0x42969276645365926372)) = box17503_11_gram451_run24 := by decide +kernel

private theorem box17503_11_gram451_run : box17503_11_gram450_left.bind (run row17503Orientation.signs 29 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a25172513251a94121a053a891a851a8a381a081) = box17503_11_gram451_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a25172513251a94121a053a891a851a8a381a081 box17503_11_gram451_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a2517251 box17503_11_gram451_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x4296927664536592637292a142a1a2714351a251725142512130 box17503_11_gram451_run16_eq (box17503_11_gram451_run24_eq)))

def box17503_11_gram451 : Tree 11 := .close 29 0x4296927664536592637292a142a1a2714351a25172514251213032107296927675a154a192a1a25172513251a94121a053a891a851a8a381a081
private theorem box17503_11_gram451_checked : box17503_11_gram451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram450_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram451_run (by decide +kernel)

private def box17503_11_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram450_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a25172513251a94153a891a851a8a38121a03210))).map Grid.toRows)
private def box17503_11_gram452_run0 : Option (Grid 11) := box17503_11_gram452_run0Rows.map Grid.ofRows
private theorem box17503_11_gram452_run0_eq : (box17503_11_gram450_right.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a25172513251a94153a891a851a8a38121a03210)) = box17503_11_gram452_run0 := by decide +kernel

private def box17503_11_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram452_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a2517251))).map Grid.toRows)
private def box17503_11_gram452_run8 : Option (Grid 11) := box17503_11_gram452_run8Rows.map Grid.ofRows
private theorem box17503_11_gram452_run8_eq : (box17503_11_gram452_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a2517251)) = box17503_11_gram452_run8 := by decide +kernel

private def box17503_11_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram452_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a14351a251725142513251))).map Grid.toRows)
private def box17503_11_gram452_run16 : Option (Grid 11) := box17503_11_gram452_run16Rows.map Grid.ofRows
private theorem box17503_11_gram452_run16_eq : (box17503_11_gram452_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a142a14351a251725142513251)) = box17503_11_gram452_run16 := by decide +kernel

private def box17503_11_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram452_run16.bind (run row17503Orientation.signs 4 0x4296927664536592))).map Grid.toRows)
private def box17503_11_gram452_run24 : Option (Grid 11) := box17503_11_gram452_run24Rows.map Grid.ofRows
private theorem box17503_11_gram452_run24_eq : (box17503_11_gram452_run16.bind (run row17503Orientation.signs 4 0x4296927664536592)) = box17503_11_gram452_run24 := by decide +kernel

private theorem box17503_11_gram452_run : box17503_11_gram450_right.bind (run row17503Orientation.signs 28 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a25172513251a94153a891a851a8a38121a03210) = box17503_11_gram452_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a25172513251a94153a891a851a8a38121a03210 box17503_11_gram452_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a2517251 box17503_11_gram452_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4296927664536592637292a142a14351a251725142513251 box17503_11_gram452_run16_eq (box17503_11_gram452_run24_eq)))

def box17503_11_gram452 : Tree 11 := .close 28 0x4296927664536592637292a142a14351a25172514251325121307296927675a154a192a1a25172513251a94153a891a851a8a38121a03210
private theorem box17503_11_gram452_checked : box17503_11_gram452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram450_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram452_run (by decide +kernel)

def box17503_11_gram450 : Tree 11 := .split 17 0xa25121a0a25121a0a251a041403121a097a175a14381a25151a8519891a484a1a081 8 10 (-105803749436503) box17503_11_gram451 box17503_11_gram452
private theorem box17503_11_gram450_checked : box17503_11_gram450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram448_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram450_run box17503_11_gram450_left_eq box17503_11_gram450_right_eq box17503_11_gram451_checked box17503_11_gram452_checked

def box17503_11_gram448 : Tree 11 := .split 25 0x95a8954354a174515198954375a154a140315198954354a193814381a941904153a891a851a884a140a1a381a08184318031 1 10 (93327434065063) box17503_11_gram449 box17503_11_gram450
private theorem box17503_11_gram448_checked : box17503_11_gram448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram444_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram448_run box17503_11_gram448_left_eq box17503_11_gram448_right_eq box17503_11_gram449_checked box17503_11_gram450_checked

def box17503_11_gram444 : Tree 11 := .split 1 0x91a8 1 8 (187267179800668) box17503_11_gram445 box17503_11_gram448
private theorem box17503_11_gram444_checked : box17503_11_gram444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram434_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram444_run box17503_11_gram444_left_eq box17503_11_gram444_right_eq box17503_11_gram445_checked box17503_11_gram448_checked

def box17503_11_gram434 : Tree 11 := .split 6 0xa0414031438191a451a484a1 8 10 (-112041907122223) box17503_11_gram435 box17503_11_gram444
private theorem box17503_11_gram434_checked : box17503_11_gram434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram424_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram434_run box17503_11_gram434_left_eq box17503_11_gram434_right_eq box17503_11_gram435_checked box17503_11_gram444_checked

def box17503_11_gram424 : Tree 11 := .split 1 0x8431 1 10 (87089276379343) box17503_11_gram425 box17503_11_gram434
theorem box17503_11_gram424_checked : box17503_11_gram424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram408_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram424_run box17503_11_gram424_left_eq box17503_11_gram424_right_eq box17503_11_gram425_checked box17503_11_gram434_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
