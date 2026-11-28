module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram930_left.bind (run row17503Orientation.signs 8 0x91a482a5a28582a5a28582a5a285408184a582a5a985a285))).map Grid.toRows)
private def box17503_15_gram931_run0 : Option (Grid 11) := box17503_15_gram931_run0Rows.map Grid.ofRows
private theorem box17503_15_gram931_run0_eq : (box17503_15_gram930_left.bind (run row17503Orientation.signs 8 0x91a482a5a28582a5a28582a5a285408184a582a5a985a285)) = box17503_15_gram931_run0 := by decide +kernel

private def box17503_15_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram931_run0.bind (run row17503Orientation.signs 4 0x91a482a5a28582a5))).map Grid.toRows)
private def box17503_15_gram931_run8 : Option (Grid 11) := box17503_15_gram931_run8Rows.map Grid.ofRows
private theorem box17503_15_gram931_run8_eq : (box17503_15_gram931_run0.bind (run row17503Orientation.signs 4 0x91a482a5a28582a5)) = box17503_15_gram931_run8 := by decide +kernel

private theorem box17503_15_gram931_run : box17503_15_gram930_left.bind (run row17503Orientation.signs 12 0x91a482a5a28582a5a28582a5a285408184a582a5a985a285) = box17503_15_gram931_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a482a5a28582a5a28582a5a285408184a582a5a985a285 box17503_15_gram931_run0_eq (box17503_15_gram931_run8_eq)

private def box17503_15_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram931_run8 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram931_left : Option (Grid 11) := box17503_15_gram931_leftRows.map Grid.ofRows
private theorem box17503_15_gram931_left_eq : splitChild? row17503Orientation.signs box17503_15_gram931_run8 0 0 1 8 (57881936604164) false = box17503_15_gram931_left := by decide +kernel

private def box17503_15_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram931_run8 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram931_right : Option (Grid 11) := box17503_15_gram931_rightRows.map Grid.ofRows
private theorem box17503_15_gram931_right_eq : splitChild? row17503Orientation.signs box17503_15_gram931_run8 0 0 1 8 (57881936604164) true = box17503_15_gram931_right := by decide +kernel

private def box17503_15_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram931_left.bind (run row17503Orientation.signs 8 0xa98061204381908170814081904187312180))).map Grid.toRows)
private def box17503_15_gram932_run0 : Option (Grid 11) := box17503_15_gram932_run0Rows.map Grid.ofRows
private theorem box17503_15_gram932_run0_eq : (box17503_15_gram931_left.bind (run row17503Orientation.signs 8 0xa98061204381908170814081904187312180)) = box17503_15_gram932_run0 := by decide +kernel

private def box17503_15_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram932_run0.bind (run row17503Orientation.signs 1 0xa980))).map Grid.toRows)
private def box17503_15_gram932_run8 : Option (Grid 11) := box17503_15_gram932_run8Rows.map Grid.ofRows
private theorem box17503_15_gram932_run8_eq : (box17503_15_gram932_run0.bind (run row17503Orientation.signs 1 0xa980)) = box17503_15_gram932_run8 := by decide +kernel

private theorem box17503_15_gram932_run : box17503_15_gram931_left.bind (run row17503Orientation.signs 9 0xa98061204381908170814081904187312180) = box17503_15_gram932_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa98061204381908170814081904187312180 box17503_15_gram932_run0_eq (box17503_15_gram932_run8_eq)

private def box17503_15_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram932_run8 0 0 1 10 (176538294099918) false).map Grid.toRows)
private def box17503_15_gram932_left : Option (Grid 11) := box17503_15_gram932_leftRows.map Grid.ofRows
private theorem box17503_15_gram932_left_eq : splitChild? row17503Orientation.signs box17503_15_gram932_run8 0 0 1 10 (176538294099918) false = box17503_15_gram932_left := by decide +kernel

private def box17503_15_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram932_run8 0 0 1 10 (176538294099918) true).map Grid.toRows)
private def box17503_15_gram932_right : Option (Grid 11) := box17503_15_gram932_rightRows.map Grid.ofRows
private theorem box17503_15_gram932_right_eq : splitChild? row17503Orientation.signs box17503_15_gram932_run8 0 0 1 10 (176538294099918) true = box17503_15_gram932_right := by decide +kernel

private def box17503_15_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram932_left.bind (run row17503Orientation.signs 8 0x908191a4a9806194908191a4408184a1a0714310))).map Grid.toRows)
private def box17503_15_gram933_run0 : Option (Grid 11) := box17503_15_gram933_run0Rows.map Grid.ofRows
private theorem box17503_15_gram933_run0_eq : (box17503_15_gram932_left.bind (run row17503Orientation.signs 8 0x908191a4a9806194908191a4408184a1a0714310)) = box17503_15_gram933_run0 := by decide +kernel

private def box17503_15_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram933_run0.bind (run row17503Orientation.signs 2 0x908191a4))).map Grid.toRows)
private def box17503_15_gram933_run8 : Option (Grid 11) := box17503_15_gram933_run8Rows.map Grid.ofRows
private theorem box17503_15_gram933_run8_eq : (box17503_15_gram933_run0.bind (run row17503Orientation.signs 2 0x908191a4)) = box17503_15_gram933_run8 := by decide +kernel

private theorem box17503_15_gram933_run : box17503_15_gram932_left.bind (run row17503Orientation.signs 10 0x908191a4a9806194908191a4408184a1a0714310) = box17503_15_gram933_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x908191a4a9806194908191a4408184a1a0714310 box17503_15_gram933_run0_eq (box17503_15_gram933_run8_eq)

private def box17503_15_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram933_run8 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram933_left : Option (Grid 11) := box17503_15_gram933_leftRows.map Grid.ofRows
private theorem box17503_15_gram933_left_eq : splitChild? row17503Orientation.signs box17503_15_gram933_run8 0 0 8 10 (-176538294099918) false = box17503_15_gram933_left := by decide +kernel

private def box17503_15_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram933_run8 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram933_right : Option (Grid 11) := box17503_15_gram933_rightRows.map Grid.ofRows
private theorem box17503_15_gram933_right_eq : splitChild? row17503Orientation.signs box17503_15_gram933_run8 0 0 8 10 (-176538294099918) true = box17503_15_gram933_right := by decide +kernel

private def box17503_15_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram933_left.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a98064a991a890a891a4a084408184a0a980))).map Grid.toRows)
private def box17503_15_gram934_run0 : Option (Grid 11) := box17503_15_gram934_run0Rows.map Grid.ofRows
private theorem box17503_15_gram934_run0_eq : (box17503_15_gram933_left.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a98064a991a890a891a4a084408184a0a980)) = box17503_15_gram934_run0 := by decide +kernel

private def box17503_15_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram934_run0.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a980))).map Grid.toRows)
private def box17503_15_gram934_run8 : Option (Grid 11) := box17503_15_gram934_run8Rows.map Grid.ofRows
private theorem box17503_15_gram934_run8_eq : (box17503_15_gram934_run0.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a980)) = box17503_15_gram934_run8 := by decide +kernel

private def box17503_15_gram934_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram934_run8.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296))).map Grid.toRows)
private def box17503_15_gram934_run16 : Option (Grid 11) := box17503_15_gram934_run16Rows.map Grid.ofRows
private theorem box17503_15_gram934_run16_eq : (box17503_15_gram934_run8.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296)) = box17503_15_gram934_run16 := by decide +kernel

private def box17503_15_gram934_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram934_run16.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a4))).map Grid.toRows)
private def box17503_15_gram934_run24 : Option (Grid 11) := box17503_15_gram934_run24Rows.map Grid.ofRows
private theorem box17503_15_gram934_run24_eq : (box17503_15_gram934_run16.bind (run row17503Orientation.signs 8 0x42966482867192a042808240429682a5a28592a4)) = box17503_15_gram934_run24 := by decide +kernel

private def box17503_15_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram934_run24.bind (run row17503Orientation.signs 2 0x42966482))).map Grid.toRows)
private def box17503_15_gram934_run32 : Option (Grid 11) := box17503_15_gram934_run32Rows.map Grid.ofRows
private theorem box17503_15_gram934_run32_eq : (box17503_15_gram934_run24.bind (run row17503Orientation.signs 2 0x42966482)) = box17503_15_gram934_run32 := by decide +kernel

private theorem box17503_15_gram934_run : box17503_15_gram933_left.bind (run row17503Orientation.signs 34 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a98064a991a890a891a4a084408184a0a980) = box17503_15_gram934_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a98064a991a890a891a4a084408184a0a980 box17503_15_gram934_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a980 box17503_15_gram934_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296 box17503_15_gram934_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x42966482867192a042808240429682a5a28592a4 box17503_15_gram934_run24_eq (box17503_15_gram934_run32_eq))))

def box17503_15_gram934 : Tree 11 := .close 34 0x42966482867192a042808240429682a5a28592a46194408184a0a9804280824064a94296a08492a142814081904184a042a0a98064a991a890a891a4a084408184a0a980
private theorem box17503_15_gram934_checked : box17503_15_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram934_run (by decide +kernel)

private theorem box17503_15_gram935_run : box17503_15_gram933_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram933_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram933_right

private def box17503_15_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram933_right 0 0 1 8 (34012996873812) false).map Grid.toRows)
private def box17503_15_gram935_left : Option (Grid 11) := box17503_15_gram935_leftRows.map Grid.ofRows
private theorem box17503_15_gram935_left_eq : splitChild? row17503Orientation.signs box17503_15_gram933_right 0 0 1 8 (34012996873812) false = box17503_15_gram935_left := by decide +kernel

private def box17503_15_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram933_right 0 0 1 8 (34012996873812) true).map Grid.toRows)
private def box17503_15_gram935_right : Option (Grid 11) := box17503_15_gram935_rightRows.map Grid.ofRows
private theorem box17503_15_gram935_right_eq : splitChild? row17503Orientation.signs box17503_15_gram933_right 0 0 1 8 (34012996873812) true = box17503_15_gram935_right := by decide +kernel

private def box17503_15_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram935_left.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a2858254428140819271843164802180431042109781728140818671804187318431))).map Grid.toRows)
private def box17503_15_gram936_run0 : Option (Grid 11) := box17503_15_gram936_run0Rows.map Grid.ofRows
private theorem box17503_15_gram936_run0_eq : (box17503_15_gram935_left.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a2858254428140819271843164802180431042109781728140818671804187318431)) = box17503_15_gram936_run0 := by decide +kernel

private def box17503_15_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram936_run0.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28582544281408192718431648021804310))).map Grid.toRows)
private def box17503_15_gram936_run8 : Option (Grid 11) := box17503_15_gram936_run8Rows.map Grid.ofRows
private theorem box17503_15_gram936_run8_eq : (box17503_15_gram936_run0.bind (run row17503Orientation.signs 8 0x8642428082408420429682a5a28582544281408192718431648021804310)) = box17503_15_gram936_run8 := by decide +kernel

private def box17503_15_gram936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram936_run8.bind (run row17503Orientation.signs 7 0x8642428082408420429682a5a285))).map Grid.toRows)
private def box17503_15_gram936_run16 : Option (Grid 11) := box17503_15_gram936_run16Rows.map Grid.ofRows
private theorem box17503_15_gram936_run16_eq : (box17503_15_gram936_run8.bind (run row17503Orientation.signs 7 0x8642428082408420429682a5a285)) = box17503_15_gram936_run16 := by decide +kernel

private theorem box17503_15_gram936_run : box17503_15_gram935_left.bind (run row17503Orientation.signs 23 0x8642428082408420429682a5a2858254428140819271843164802180431042109781728140818671804187318431) = box17503_15_gram936_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8642428082408420429682a5a2858254428140819271843164802180431042109781728140818671804187318431 box17503_15_gram936_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8642428082408420429682a5a28582544281408192718431648021804310 box17503_15_gram936_run8_eq (box17503_15_gram936_run16_eq))

def box17503_15_gram936 : Tree 11 := .close 23 0x8642428082408420429682a5a2858254428140819271843164802180431042109781728140818671804187318431
private theorem box17503_15_gram936_checked : box17503_15_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram935_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram936_run (by decide +kernel)

private def box17503_15_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram935_right.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a9802180421091a884a19081408180312180))).map Grid.toRows)
private def box17503_15_gram937_run0 : Option (Grid 11) := box17503_15_gram937_run0Rows.map Grid.ofRows
private theorem box17503_15_gram937_run0_eq : (box17503_15_gram935_right.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a9802180421091a884a19081408180312180)) = box17503_15_gram937_run0 := by decide +kernel

private def box17503_15_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram937_run0.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a980))).map Grid.toRows)
private def box17503_15_gram937_run8 : Option (Grid 11) := box17503_15_gram937_run8Rows.map Grid.ofRows
private theorem box17503_15_gram937_run8_eq : (box17503_15_gram937_run0.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a980)) = box17503_15_gram937_run8 := by decide +kernel

private def box17503_15_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram937_run8.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a04280))).map Grid.toRows)
private def box17503_15_gram937_run16 : Option (Grid 11) := box17503_15_gram937_run16Rows.map Grid.ofRows
private theorem box17503_15_gram937_run16_eq : (box17503_15_gram937_run8.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a04280)) = box17503_15_gram937_run16 := by decide +kernel

private def box17503_15_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram937_run16.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a0824064204296))).map Grid.toRows)
private def box17503_15_gram937_run24 : Option (Grid 11) := box17503_15_gram937_run24Rows.map Grid.ofRows
private theorem box17503_15_gram937_run24_eq : (box17503_15_gram937_run16.bind (run row17503Orientation.signs 8 0x84624280824084206420429682a5a2854081867184a0824064204296)) = box17503_15_gram937_run24 := by decide +kernel

private def box17503_15_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram937_run24.bind (run row17503Orientation.signs 6 0x846242808240842064204296))).map Grid.toRows)
private def box17503_15_gram937_run32 : Option (Grid 11) := box17503_15_gram937_run32Rows.map Grid.ofRows
private theorem box17503_15_gram937_run32_eq : (box17503_15_gram937_run24.bind (run row17503Orientation.signs 6 0x846242808240842064204296)) = box17503_15_gram937_run32 := by decide +kernel

private theorem box17503_15_gram937_run : box17503_15_gram935_right.bind (run row17503Orientation.signs 38 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a9802180421091a884a19081408180312180) = box17503_15_gram937_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a9802180421091a884a19081408180312180 box17503_15_gram937_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a980 box17503_15_gram937_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a04280 box17503_15_gram937_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x84624280824084206420429682a5a2854081867184a0824064204296 box17503_15_gram937_run24_eq (box17503_15_gram937_run32_eq))))

def box17503_15_gram937 : Tree 11 := .close 38 0x84624280824084206420429682a5a2854081867184a08240642042966194608492a140818671a04184a0428064a982a5a285825442814081a041a9802180421091a884a19081408180312180
private theorem box17503_15_gram937_checked : box17503_15_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram935_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram937_run (by decide +kernel)

def box17503_15_gram935 : Tree 11 := .split 0 0x0 1 8 (34012996873812) box17503_15_gram936 box17503_15_gram937
private theorem box17503_15_gram935_checked : box17503_15_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram933_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram935_run box17503_15_gram935_left_eq box17503_15_gram935_right_eq box17503_15_gram936_checked box17503_15_gram937_checked

def box17503_15_gram933 : Tree 11 := .split 10 0x908191a4a9806194908191a4408184a1a0714310 8 10 (-176538294099918) box17503_15_gram934 box17503_15_gram935
private theorem box17503_15_gram933_checked : box17503_15_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram932_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram933_run box17503_15_gram933_left_eq box17503_15_gram933_right_eq box17503_15_gram934_checked box17503_15_gram935_checked

private def box17503_15_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram932_right.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8a38591a470a487a3a071a341a0414310))).map Grid.toRows)
private def box17503_15_gram938_run0 : Option (Grid 11) := box17503_15_gram938_run0Rows.map Grid.ofRows
private theorem box17503_15_gram938_run0_eq : (box17503_15_gram932_right.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8a38591a470a487a3a071a341a0414310)) = box17503_15_gram938_run0 := by decide +kernel

private def box17503_15_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run0.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8))).map Grid.toRows)
private def box17503_15_gram938_run8 : Option (Grid 11) := box17503_15_gram938_run8Rows.map Grid.ofRows
private theorem box17503_15_gram938_run8_eq : (box17503_15_gram938_run0.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8)) = box17503_15_gram938_run8 := by decide +kernel

private def box17503_15_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run8.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a4))).map Grid.toRows)
private def box17503_15_gram938_run16 : Option (Grid 11) := box17503_15_gram938_run16Rows.map Grid.ofRows
private theorem box17503_15_gram938_run16_eq : (box17503_15_gram938_run8.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a4)) = box17503_15_gram938_run16 := by decide +kernel

private def box17503_15_gram938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run16.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a374838073978172817081))).map Grid.toRows)
private def box17503_15_gram938_run24 : Option (Grid 11) := box17503_15_gram938_run24Rows.map Grid.ofRows
private theorem box17503_15_gram938_run24_eq : (box17503_15_gram938_run16.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a374838073978172817081)) = box17503_15_gram938_run24 := by decide +kernel

private def box17503_15_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run24.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a4))).map Grid.toRows)
private def box17503_15_gram938_run32 : Option (Grid 11) := box17503_15_gram938_run32Rows.map Grid.ofRows
private theorem box17503_15_gram938_run32_eq : (box17503_15_gram938_run24.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a4)) = box17503_15_gram938_run32 := by decide +kernel

private def box17503_15_gram938_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run32.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071))).map Grid.toRows)
private def box17503_15_gram938_run40 : Option (Grid 11) := box17503_15_gram938_run40Rows.map Grid.ofRows
private theorem box17503_15_gram938_run40_eq : (box17503_15_gram938_run32.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071)) = box17503_15_gram938_run40 := by decide +kernel

private def box17503_15_gram938_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run40.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296))).map Grid.toRows)
private def box17503_15_gram938_run48 : Option (Grid 11) := box17503_15_gram938_run48Rows.map Grid.ofRows
private theorem box17503_15_gram938_run48_eq : (box17503_15_gram938_run40.bind (run row17503Orientation.signs 8 0xa0424296a285648292814081867184a064804280218082404296)) = box17503_15_gram938_run48 := by decide +kernel

private def box17503_15_gram938_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram938_run48.bind (run row17503Orientation.signs 5 0xa0424296a28564829281))).map Grid.toRows)
private def box17503_15_gram938_run56 : Option (Grid 11) := box17503_15_gram938_run56Rows.map Grid.ofRows
private theorem box17503_15_gram938_run56_eq : (box17503_15_gram938_run48.bind (run row17503Orientation.signs 5 0xa0424296a28564829281)) = box17503_15_gram938_run56 := by decide +kernel

private theorem box17503_15_gram938_run : box17503_15_gram932_right.bind (run row17503Orientation.signs 61 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8a38591a470a487a3a071a341a0414310) = box17503_15_gram938_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8a38591a470a487a3a071a341a0414310 box17503_15_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 45 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8 box17503_15_gram938_run8_eq (run_from_eq row17503Orientation.signs 8 37 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a4 box17503_15_gram938_run16_eq (run_from_eq row17503Orientation.signs 8 29 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a374838073978172817081 box17503_15_gram938_run24_eq (run_from_eq row17503Orientation.signs 8 21 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a4 box17503_15_gram938_run32_eq (run_from_eq row17503Orientation.signs 8 13 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071 box17503_15_gram938_run40_eq (run_from_eq row17503Orientation.signs 8 5 0xa0424296a285648292814081867184a064804280218082404296 box17503_15_gram938_run48_eq (box17503_15_gram938_run56_eq)))))))

def box17503_15_gram938 : Tree 11 := .close 61 0xa0424296a285648292814081867184a064804280218082404296619487a380734281408186719271a071a34184a042a0648021806120431091a470a4619487a37483807397817281708140818671a34184a0a9802180431091a470a4619480739081408184a0a98091a8a38591a470a487a3a071a341a0414310
private theorem box17503_15_gram938_checked : box17503_15_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram932_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram938_run (by decide +kernel)

def box17503_15_gram932 : Tree 11 := .split 9 0xa98061204381908170814081904187312180 1 10 (176538294099918) box17503_15_gram933 box17503_15_gram938
private theorem box17503_15_gram932_checked : box17503_15_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram931_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram932_run box17503_15_gram932_left_eq box17503_15_gram932_right_eq box17503_15_gram933_checked box17503_15_gram938_checked

private def box17503_15_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram931_right.bind (run row17503Orientation.signs 8 0x9081a09891a4a981908191a887a190418031))).map Grid.toRows)
private def box17503_15_gram939_run0 : Option (Grid 11) := box17503_15_gram939_run0Rows.map Grid.ofRows
private theorem box17503_15_gram939_run0_eq : (box17503_15_gram931_right.bind (run row17503Orientation.signs 8 0x9081a09891a4a981908191a887a190418031)) = box17503_15_gram939_run0 := by decide +kernel

private def box17503_15_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram939_run0.bind (run row17503Orientation.signs 1 0x9081))).map Grid.toRows)
private def box17503_15_gram939_run8 : Option (Grid 11) := box17503_15_gram939_run8Rows.map Grid.ofRows
private theorem box17503_15_gram939_run8_eq : (box17503_15_gram939_run0.bind (run row17503Orientation.signs 1 0x9081)) = box17503_15_gram939_run8 := by decide +kernel

private theorem box17503_15_gram939_run : box17503_15_gram931_right.bind (run row17503Orientation.signs 9 0x9081a09891a4a981908191a887a190418031) = box17503_15_gram939_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9081a09891a4a981908191a887a190418031 box17503_15_gram939_run0_eq (box17503_15_gram939_run8_eq)

private def box17503_15_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram939_run8 0 0 1 10 (176538294099918) false).map Grid.toRows)
private def box17503_15_gram939_left : Option (Grid 11) := box17503_15_gram939_leftRows.map Grid.ofRows
private theorem box17503_15_gram939_left_eq : splitChild? row17503Orientation.signs box17503_15_gram939_run8 0 0 1 10 (176538294099918) false = box17503_15_gram939_left := by decide +kernel

private def box17503_15_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram939_run8 0 0 1 10 (176538294099918) true).map Grid.toRows)
private def box17503_15_gram939_right : Option (Grid 11) := box17503_15_gram939_rightRows.map Grid.ofRows
private theorem box17503_15_gram939_right_eq : splitChild? row17503Orientation.signs box17503_15_gram939_run8 0 0 1 10 (176538294099918) true = box17503_15_gram939_right := by decide +kernel

private theorem box17503_15_gram940_run : box17503_15_gram939_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram939_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram939_left

private def box17503_15_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram939_left 0 0 8 10 (-176538294099918) false).map Grid.toRows)
private def box17503_15_gram940_left : Option (Grid 11) := box17503_15_gram940_leftRows.map Grid.ofRows
private theorem box17503_15_gram940_left_eq : splitChild? row17503Orientation.signs box17503_15_gram939_left 0 0 8 10 (-176538294099918) false = box17503_15_gram940_left := by decide +kernel

private def box17503_15_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram939_left 0 0 8 10 (-176538294099918) true).map Grid.toRows)
private def box17503_15_gram940_right : Option (Grid 11) := box17503_15_gram940_rightRows.map Grid.ofRows
private theorem box17503_15_gram940_right_eq : splitChild? row17503Orientation.signs box17503_15_gram939_left 0 0 8 10 (-176538294099918) true = box17503_15_gram940_right := by decide +kernel

private def box17503_15_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram940_left.bind (run row17503Orientation.signs 2 0xa19491a8))).map Grid.toRows)
private def box17503_15_gram941_run0 : Option (Grid 11) := box17503_15_gram941_run0Rows.map Grid.ofRows
private theorem box17503_15_gram941_run0_eq : (box17503_15_gram940_left.bind (run row17503Orientation.signs 2 0xa19491a8)) = box17503_15_gram941_run0 := by decide +kernel

private theorem box17503_15_gram941_run : box17503_15_gram940_left.bind (run row17503Orientation.signs 2 0xa19491a8) = box17503_15_gram941_run0 :=
  box17503_15_gram941_run0_eq

def box17503_15_gram941 : Tree 11 := .close 2 0xa19491a8
private theorem box17503_15_gram941_checked : box17503_15_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram940_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram941_run (by decide +kernel)

private def box17503_15_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram940_right.bind (run row17503Orientation.signs 5 0x619484a964a991a4a980))).map Grid.toRows)
private def box17503_15_gram942_run0 : Option (Grid 11) := box17503_15_gram942_run0Rows.map Grid.ofRows
private theorem box17503_15_gram942_run0_eq : (box17503_15_gram940_right.bind (run row17503Orientation.signs 5 0x619484a964a991a4a980)) = box17503_15_gram942_run0 := by decide +kernel

private theorem box17503_15_gram942_run : box17503_15_gram940_right.bind (run row17503Orientation.signs 5 0x619484a964a991a4a980) = box17503_15_gram942_run0 :=
  box17503_15_gram942_run0_eq

private def box17503_15_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram942_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram942_left : Option (Grid 11) := box17503_15_gram942_leftRows.map Grid.ofRows
private theorem box17503_15_gram942_left_eq : splitChild? row17503Orientation.signs box17503_15_gram942_run0 0 0 1 8 (81750876334516) false = box17503_15_gram942_left := by decide +kernel

private def box17503_15_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram942_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram942_right : Option (Grid 11) := box17503_15_gram942_rightRows.map Grid.ofRows
private theorem box17503_15_gram942_right_eq : splitChild? row17503Orientation.signs box17503_15_gram942_run0 0 0 1 8 (81750876334516) true = box17503_15_gram942_right := by decide +kernel

private def box17503_15_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram942_left.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a2858254928142814081867184a06480218061204210a09890814081867180312180))).map Grid.toRows)
private def box17503_15_gram943_run0 : Option (Grid 11) := box17503_15_gram943_run0Rows.map Grid.ofRows
private theorem box17503_15_gram943_run0_eq : (box17503_15_gram942_left.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a2858254928142814081867184a06480218061204210a09890814081867180312180)) = box17503_15_gram943_run0 := by decide +kernel

private def box17503_15_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram943_run0.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a2858254928142814081867184a064802180))).map Grid.toRows)
private def box17503_15_gram943_run8 : Option (Grid 11) := box17503_15_gram943_run8Rows.map Grid.ofRows
private theorem box17503_15_gram943_run8_eq : (box17503_15_gram943_run0.bind (run row17503Orientation.signs 8 0x4296648242808240429682a5a2858254928142814081867184a064802180)) = box17503_15_gram943_run8 := by decide +kernel

private def box17503_15_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram943_run8.bind (run row17503Orientation.signs 7 0x4296648242808240429682a5a285))).map Grid.toRows)
private def box17503_15_gram943_run16 : Option (Grid 11) := box17503_15_gram943_run16Rows.map Grid.ofRows
private theorem box17503_15_gram943_run16_eq : (box17503_15_gram943_run8.bind (run row17503Orientation.signs 7 0x4296648242808240429682a5a285)) = box17503_15_gram943_run16 := by decide +kernel

private theorem box17503_15_gram943_run : box17503_15_gram942_left.bind (run row17503Orientation.signs 23 0x4296648242808240429682a5a2858254928142814081867184a06480218061204210a09890814081867180312180) = box17503_15_gram943_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4296648242808240429682a5a2858254928142814081867184a06480218061204210a09890814081867180312180 box17503_15_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4296648242808240429682a5a2858254928142814081867184a064802180 box17503_15_gram943_run8_eq (box17503_15_gram943_run16_eq))

def box17503_15_gram943 : Tree 11 := .close 23 0x4296648242808240429682a5a2858254928142814081867184a06480218061204210a09890814081867180312180
private theorem box17503_15_gram943_checked : box17503_15_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram942_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram943_run (by decide +kernel)

private def box17503_15_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram942_right.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a0987183867387a184a1a081908140818031))).map Grid.toRows)
private def box17503_15_gram944_run0 : Option (Grid 11) := box17503_15_gram944_run0Rows.map Grid.ofRows
private theorem box17503_15_gram944_run0_eq : (box17503_15_gram942_right.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a0987183867387a184a1a081908140818031)) = box17503_15_gram944_run0 := by decide +kernel

private def box17503_15_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram944_run0.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a098))).map Grid.toRows)
private def box17503_15_gram944_run8 : Option (Grid 11) := box17503_15_gram944_run8Rows.map Grid.ofRows
private theorem box17503_15_gram944_run8_eq : (box17503_15_gram944_run0.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a098)) = box17503_15_gram944_run8 := by decide +kernel

private def box17503_15_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram944_run8.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081))).map Grid.toRows)
private def box17503_15_gram944_run16 : Option (Grid 11) := box17503_15_gram944_run16Rows.map Grid.ofRows
private theorem box17503_15_gram944_run16_eq : (box17503_15_gram944_run8.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081)) = box17503_15_gram944_run16 := by decide +kernel

private def box17503_15_gram944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram944_run16.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5))).map Grid.toRows)
private def box17503_15_gram944_run24 : Option (Grid 11) := box17503_15_gram944_run24Rows.map Grid.ofRows
private theorem box17503_15_gram944_run24_eq : (box17503_15_gram944_run16.bind (run row17503Orientation.signs 8 0x6092608290816081927172618621218082406120429682a5)) = box17503_15_gram944_run24 := by decide +kernel

private def box17503_15_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram944_run24.bind (run row17503Orientation.signs 4 0x6092608290816081))).map Grid.toRows)
private def box17503_15_gram944_run32 : Option (Grid 11) := box17503_15_gram944_run32Rows.map Grid.ofRows
private theorem box17503_15_gram944_run32_eq : (box17503_15_gram944_run24.bind (run row17503Orientation.signs 4 0x6092608290816081)) = box17503_15_gram944_run32 := by decide +kernel

private theorem box17503_15_gram944_run : box17503_15_gram942_right.bind (run row17503Orientation.signs 36 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a0987183867387a184a1a081908140818031) = box17503_15_gram944_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a0987183867387a184a1a081908140818031 box17503_15_gram944_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a098 box17503_15_gram944_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081 box17503_15_gram944_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x6092608290816081927172618621218082406120429682a5 box17503_15_gram944_run24_eq (box17503_15_gram944_run32_eq))))

def box17503_15_gram944 : Tree 11 := .close 36 0x6092608290816081927172618621218082406120429682a5a28561948254605292a1978142814081867142a084906480218091a850a8a0987183867387a184a1a081908140818031
private theorem box17503_15_gram944_checked : box17503_15_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram942_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram944_run (by decide +kernel)

def box17503_15_gram942 : Tree 11 := .split 5 0x619484a964a991a4a980 1 8 (81750876334516) box17503_15_gram943 box17503_15_gram944
private theorem box17503_15_gram942_checked : box17503_15_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram940_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram942_run box17503_15_gram942_left_eq box17503_15_gram942_right_eq box17503_15_gram943_checked box17503_15_gram944_checked

def box17503_15_gram940 : Tree 11 := .split 0 0x0 8 10 (-176538294099918) box17503_15_gram941 box17503_15_gram942
private theorem box17503_15_gram940_checked : box17503_15_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram939_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram940_run box17503_15_gram940_left_eq box17503_15_gram940_right_eq box17503_15_gram941_checked box17503_15_gram942_checked

private def box17503_15_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram939_right.bind (run row17503Orientation.signs 8 0x608260818261803186216180218081a961a982a591a4a194619460848491a9418031648081a991a886a791a487a184a1a841a980))).map Grid.toRows)
private def box17503_15_gram945_run0 : Option (Grid 11) := box17503_15_gram945_run0Rows.map Grid.ofRows
private theorem box17503_15_gram945_run0_eq : (box17503_15_gram939_right.bind (run row17503Orientation.signs 8 0x608260818261803186216180218081a961a982a591a4a194619460848491a9418031648081a991a886a791a487a184a1a841a980)) = box17503_15_gram945_run0 := by decide +kernel

private def box17503_15_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram945_run0.bind (run row17503Orientation.signs 8 0x608260818261803186216180218081a961a982a591a4a194619460848491a94180316480))).map Grid.toRows)
private def box17503_15_gram945_run8 : Option (Grid 11) := box17503_15_gram945_run8Rows.map Grid.ofRows
private theorem box17503_15_gram945_run8_eq : (box17503_15_gram945_run0.bind (run row17503Orientation.signs 8 0x608260818261803186216180218081a961a982a591a4a194619460848491a94180316480)) = box17503_15_gram945_run8 := by decide +kernel

private def box17503_15_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram945_run8.bind (run row17503Orientation.signs 8 0x608260818261803186216180218081a961a982a5))).map Grid.toRows)
private def box17503_15_gram945_run16 : Option (Grid 11) := box17503_15_gram945_run16Rows.map Grid.ofRows
private theorem box17503_15_gram945_run16_eq : (box17503_15_gram945_run8.bind (run row17503Orientation.signs 8 0x608260818261803186216180218081a961a982a5)) = box17503_15_gram945_run16 := by decide +kernel

private def box17503_15_gram945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram945_run16.bind (run row17503Orientation.signs 2 0x60826081))).map Grid.toRows)
private def box17503_15_gram945_run24 : Option (Grid 11) := box17503_15_gram945_run24Rows.map Grid.ofRows
private theorem box17503_15_gram945_run24_eq : (box17503_15_gram945_run16.bind (run row17503Orientation.signs 2 0x60826081)) = box17503_15_gram945_run24 := by decide +kernel

private theorem box17503_15_gram945_run : box17503_15_gram939_right.bind (run row17503Orientation.signs 26 0x608260818261803186216180218081a961a982a591a4a194619460848491a9418031648081a991a886a791a487a184a1a841a980) = box17503_15_gram945_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x608260818261803186216180218081a961a982a591a4a194619460848491a9418031648081a991a886a791a487a184a1a841a980 box17503_15_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x608260818261803186216180218081a961a982a591a4a194619460848491a94180316480 box17503_15_gram945_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x608260818261803186216180218081a961a982a5 box17503_15_gram945_run16_eq (box17503_15_gram945_run24_eq)))

def box17503_15_gram945 : Tree 11 := .close 26 0x608260818261803186216180218081a961a982a591a4a194619460848491a9418031648081a991a886a791a487a184a1a841a980
private theorem box17503_15_gram945_checked : box17503_15_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram939_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram945_run (by decide +kernel)

def box17503_15_gram939 : Tree 11 := .split 9 0x9081a09891a4a981908191a887a190418031 1 10 (176538294099918) box17503_15_gram940 box17503_15_gram945
private theorem box17503_15_gram939_checked : box17503_15_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram931_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram939_run box17503_15_gram939_left_eq box17503_15_gram939_right_eq box17503_15_gram940_checked box17503_15_gram945_checked

def box17503_15_gram931 : Tree 11 := .split 12 0x91a482a5a28582a5a28582a5a285408184a582a5a985a285 1 8 (57881936604164) box17503_15_gram932 box17503_15_gram939
theorem box17503_15_gram931_checked : box17503_15_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram930_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram931_run box17503_15_gram931_left_eq box17503_15_gram931_right_eq box17503_15_gram932_checked box17503_15_gram939_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
