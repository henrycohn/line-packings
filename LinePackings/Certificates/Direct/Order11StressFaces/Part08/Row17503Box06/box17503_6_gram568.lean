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
private def box17503_6_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram567_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_6_gram568_run0 : Option (Grid 11) := box17503_6_gram568_run0Rows.map Grid.ofRows
private theorem box17503_6_gram568_run0_eq : (box17503_6_gram567_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_6_gram568_run0 := by decide +kernel

private theorem box17503_6_gram568_run : box17503_6_gram567_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_6_gram568_run0 :=
  box17503_6_gram568_run0_eq

private def box17503_6_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram568_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram568_left : Option (Grid 11) := box17503_6_gram568_leftRows.map Grid.ofRows
private theorem box17503_6_gram568_left_eq : splitChild? row17503Orientation.signs box17503_6_gram568_run0 0 0 1 8 (123295766157314) false = box17503_6_gram568_left := by decide +kernel

private def box17503_6_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram568_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram568_right : Option (Grid 11) := box17503_6_gram568_rightRows.map Grid.ofRows
private theorem box17503_6_gram568_right_eq : splitChild? row17503Orientation.signs box17503_6_gram568_run0 0 0 1 8 (123295766157314) true = box17503_6_gram568_right := by decide +kernel

private def box17503_6_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram568_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram569_run0 : Option (Grid 11) := box17503_6_gram569_run0Rows.map Grid.ofRows
private theorem box17503_6_gram569_run0_eq : (box17503_6_gram568_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram569_run0 := by decide +kernel

private theorem box17503_6_gram569_run : box17503_6_gram568_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram569_run0 :=
  box17503_6_gram569_run0_eq

private def box17503_6_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram569_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram569_left : Option (Grid 11) := box17503_6_gram569_leftRows.map Grid.ofRows
private theorem box17503_6_gram569_left_eq : splitChild? row17503Orientation.signs box17503_6_gram569_run0 0 0 1 10 (133628207861626) false = box17503_6_gram569_left := by decide +kernel

private def box17503_6_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram569_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram569_right : Option (Grid 11) := box17503_6_gram569_rightRows.map Grid.ofRows
private theorem box17503_6_gram569_right_eq : splitChild? row17503Orientation.signs box17503_6_gram569_run0 0 0 1 10 (133628207861626) true = box17503_6_gram569_right := by decide +kernel

private def box17503_6_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram569_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1))).map Grid.toRows)
private def box17503_6_gram570_run0 : Option (Grid 11) := box17503_6_gram570_run0Rows.map Grid.ofRows
private theorem box17503_6_gram570_run0_eq : (box17503_6_gram569_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1)) = box17503_6_gram570_run0 := by decide +kernel

private theorem box17503_6_gram570_run : box17503_6_gram569_left.bind (run row17503Orientation.signs 4 0xa0419041408184a1) = box17503_6_gram570_run0 :=
  box17503_6_gram570_run0_eq

private def box17503_6_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram570_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram570_left : Option (Grid 11) := box17503_6_gram570_leftRows.map Grid.ofRows
private theorem box17503_6_gram570_left_eq : splitChild? row17503Orientation.signs box17503_6_gram570_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram570_left := by decide +kernel

private def box17503_6_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram570_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram570_right : Option (Grid 11) := box17503_6_gram570_rightRows.map Grid.ofRows
private theorem box17503_6_gram570_right_eq : splitChild? row17503Orientation.signs box17503_6_gram570_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram570_right := by decide +kernel

private def box17503_6_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram570_left.bind (run row17503Orientation.signs 8 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a0218050a882a5a28584a190a1a981a381a081))).map Grid.toRows)
private def box17503_6_gram571_run0 : Option (Grid 11) := box17503_6_gram571_run0Rows.map Grid.ofRows
private theorem box17503_6_gram571_run0_eq : (box17503_6_gram570_left.bind (run row17503Orientation.signs 8 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a0218050a882a5a28584a190a1a981a381a081)) = box17503_6_gram571_run0 := by decide +kernel

private def box17503_6_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram571_run0.bind (run row17503Orientation.signs 8 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a02180))).map Grid.toRows)
private def box17503_6_gram571_run8 : Option (Grid 11) := box17503_6_gram571_run8Rows.map Grid.ofRows
private theorem box17503_6_gram571_run8_eq : (box17503_6_gram571_run0.bind (run row17503Orientation.signs 8 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a02180)) = box17503_6_gram571_run8 := by decide +kernel

private def box17503_6_gram571_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram571_run8.bind (run row17503Orientation.signs 8 0x32102176619491a272a1a98064802180642032a8a285))).map Grid.toRows)
private def box17503_6_gram571_run16 : Option (Grid 11) := box17503_6_gram571_run16Rows.map Grid.ofRows
private theorem box17503_6_gram571_run16_eq : (box17503_6_gram571_run8.bind (run row17503Orientation.signs 8 0x32102176619491a272a1a98064802180642032a8a285)) = box17503_6_gram571_run16 := by decide +kernel

private def box17503_6_gram571_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram571_run16.bind (run row17503Orientation.signs 3 0x321021766194))).map Grid.toRows)
private def box17503_6_gram571_run24 : Option (Grid 11) := box17503_6_gram571_run24Rows.map Grid.ofRows
private theorem box17503_6_gram571_run24_eq : (box17503_6_gram571_run16.bind (run row17503Orientation.signs 3 0x321021766194)) = box17503_6_gram571_run24 := by decide +kernel

private theorem box17503_6_gram571_run : box17503_6_gram570_left.bind (run row17503Orientation.signs 27 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a0218050a882a5a28584a190a1a981a381a081) = box17503_6_gram571_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a0218050a882a5a28584a190a1a981a381a081 box17503_6_gram571_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a02180 box17503_6_gram571_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x32102176619491a272a1a98064802180642032a8a285 box17503_6_gram571_run16_eq (box17503_6_gram571_run24_eq)))

def box17503_6_gram571 : Tree 11 := .close 27 0x32102176619491a272a1a98064802180642032a8a2858231428061203210605242a142a0218050a882a5a28584a190a1a981a381a081
private theorem box17503_6_gram571_checked : box17503_6_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram570_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram571_run (by decide +kernel)

private def box17503_6_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram570_right.bind (run row17503Orientation.signs 6 0x6052215051a850a884a1a081))).map Grid.toRows)
private def box17503_6_gram572_run0 : Option (Grid 11) := box17503_6_gram572_run0Rows.map Grid.ofRows
private theorem box17503_6_gram572_run0_eq : (box17503_6_gram570_right.bind (run row17503Orientation.signs 6 0x6052215051a850a884a1a081)) = box17503_6_gram572_run0 := by decide +kernel

private theorem box17503_6_gram572_run : box17503_6_gram570_right.bind (run row17503Orientation.signs 6 0x6052215051a850a884a1a081) = box17503_6_gram572_run0 :=
  box17503_6_gram572_run0_eq

private def box17503_6_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram572_run0 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram572_left : Option (Grid 11) := box17503_6_gram572_leftRows.map Grid.ofRows
private theorem box17503_6_gram572_left_eq : splitChild? row17503Orientation.signs box17503_6_gram572_run0 0 0 1 8 (110973928951480) false = box17503_6_gram572_left := by decide +kernel

private def box17503_6_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram572_run0 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram572_right : Option (Grid 11) := box17503_6_gram572_rightRows.map Grid.ofRows
private theorem box17503_6_gram572_right_eq : splitChild? row17503Orientation.signs box17503_6_gram572_run0 0 0 1 8 (110973928951480) true = box17503_6_gram572_right := by decide +kernel

private def box17503_6_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram572_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a280918021a9a28591849084a082906284a192a182a1a981a0814081a25180312180))).map Grid.toRows)
private def box17503_6_gram573_run0 : Option (Grid 11) := box17503_6_gram573_run0Rows.map Grid.ofRows
private theorem box17503_6_gram573_run0_eq : (box17503_6_gram572_left.bind (run row17503Orientation.signs 8 0xa92121a0a980a280918021a9a28591849084a082906284a192a182a1a981a0814081a25180312180)) = box17503_6_gram573_run0 := by decide +kernel

private def box17503_6_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram573_run0.bind (run row17503Orientation.signs 8 0xa92121a0a980a280918021a9a28591849084a082906284a1))).map Grid.toRows)
private def box17503_6_gram573_run8 : Option (Grid 11) := box17503_6_gram573_run8Rows.map Grid.ofRows
private theorem box17503_6_gram573_run8_eq : (box17503_6_gram573_run0.bind (run row17503Orientation.signs 8 0xa92121a0a980a280918021a9a28591849084a082906284a1)) = box17503_6_gram573_run8 := by decide +kernel

private def box17503_6_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram573_run8.bind (run row17503Orientation.signs 4 0xa92121a0a980a280))).map Grid.toRows)
private def box17503_6_gram573_run16 : Option (Grid 11) := box17503_6_gram573_run16Rows.map Grid.ofRows
private theorem box17503_6_gram573_run16_eq : (box17503_6_gram573_run8.bind (run row17503Orientation.signs 4 0xa92121a0a980a280)) = box17503_6_gram573_run16 := by decide +kernel

private theorem box17503_6_gram573_run : box17503_6_gram572_left.bind (run row17503Orientation.signs 20 0xa92121a0a980a280918021a9a28591849084a082906284a192a182a1a981a0814081a25180312180) = box17503_6_gram573_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa92121a0a980a280918021a9a28591849084a082906284a192a182a1a981a0814081a25180312180 box17503_6_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa92121a0a980a280918021a9a28591849084a082906284a1 box17503_6_gram573_run8_eq (box17503_6_gram573_run16_eq))

def box17503_6_gram573 : Tree 11 := .close 20 0xa92121a0a980a280918021a9a28591849084a082906284a192a182a1a981a0814081a25180312180
private theorem box17503_6_gram573_checked : box17503_6_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram572_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram573_run (by decide +kernel)

private def box17503_6_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram572_right.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25182a042a0a98064802180215051a884a1a0818031))).map Grid.toRows)
private def box17503_6_gram574_run0 : Option (Grid 11) := box17503_6_gram574_run0Rows.map Grid.ofRows
private theorem box17503_6_gram574_run0_eq : (box17503_6_gram572_right.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25182a042a0a98064802180215051a884a1a0818031)) = box17503_6_gram574_run0 := by decide +kernel

private def box17503_6_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram574_run0.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25182a042a0))).map Grid.toRows)
private def box17503_6_gram574_run8 : Option (Grid 11) := box17503_6_gram574_run8Rows.map Grid.ofRows
private theorem box17503_6_gram574_run8_eq : (box17503_6_gram574_run0.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25182a042a0)) = box17503_6_gram574_run8 := by decide +kernel

private theorem box17503_6_gram574_run : box17503_6_gram572_right.bind (run row17503Orientation.signs 16 0x8420429692a142814081a25182a042a0a98064802180215051a884a1a0818031) = box17503_6_gram574_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8420429692a142814081a25182a042a0a98064802180215051a884a1a0818031 box17503_6_gram574_run0_eq (box17503_6_gram574_run8_eq)

def box17503_6_gram574 : Tree 11 := .close 16 0x8420429692a142814081a25182a042a0a98064802180215051a884a1a0818031
private theorem box17503_6_gram574_checked : box17503_6_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram572_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram574_run (by decide +kernel)

def box17503_6_gram572 : Tree 11 := .split 6 0x6052215051a850a884a1a081 1 8 (110973928951480) box17503_6_gram573 box17503_6_gram574
private theorem box17503_6_gram572_checked : box17503_6_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram572_run box17503_6_gram572_left_eq box17503_6_gram572_right_eq box17503_6_gram573_checked box17503_6_gram574_checked

def box17503_6_gram570 : Tree 11 := .split 4 0xa0419041408184a1 8 10 (-133628207861628) box17503_6_gram571 box17503_6_gram572
private theorem box17503_6_gram570_checked : box17503_6_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram570_run box17503_6_gram570_left_eq box17503_6_gram570_right_eq box17503_6_gram571_checked box17503_6_gram572_checked

private def box17503_6_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram569_right.bind (run row17503Orientation.signs 4 0x9031938191a451a4))).map Grid.toRows)
private def box17503_6_gram575_run0 : Option (Grid 11) := box17503_6_gram575_run0Rows.map Grid.ofRows
private theorem box17503_6_gram575_run0_eq : (box17503_6_gram569_right.bind (run row17503Orientation.signs 4 0x9031938191a451a4)) = box17503_6_gram575_run0 := by decide +kernel

private theorem box17503_6_gram575_run : box17503_6_gram569_right.bind (run row17503Orientation.signs 4 0x9031938191a451a4) = box17503_6_gram575_run0 :=
  box17503_6_gram575_run0_eq

private def box17503_6_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram575_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram575_left : Option (Grid 11) := box17503_6_gram575_leftRows.map Grid.ofRows
private theorem box17503_6_gram575_left_eq : splitChild? row17503Orientation.signs box17503_6_gram575_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram575_left := by decide +kernel

private def box17503_6_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram575_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram575_right : Option (Grid 11) := box17503_6_gram575_rightRows.map Grid.ofRows
private theorem box17503_6_gram575_right_eq : splitChild? row17503Orientation.signs box17503_6_gram575_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram575_right := by decide +kernel

private def box17503_6_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram575_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231321091a2a321a9802180a285823132109081218091a882a5a081))).map Grid.toRows)
private def box17503_6_gram576_run0 : Option (Grid 11) := box17503_6_gram576_run0Rows.map Grid.ofRows
private theorem box17503_6_gram576_run0_eq : (box17503_6_gram575_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231321091a2a321a9802180a285823132109081218091a882a5a081)) = box17503_6_gram576_run0 := by decide +kernel

private def box17503_6_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram576_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231321091a2a321a9802180))).map Grid.toRows)
private def box17503_6_gram576_run8 : Option (Grid 11) := box17503_6_gram576_run8Rows.map Grid.ofRows
private theorem box17503_6_gram576_run8_eq : (box17503_6_gram576_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a2859381a9418231321091a2a321a9802180)) = box17503_6_gram576_run8 := by decide +kernel

private def box17503_6_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram576_run8.bind (run row17503Orientation.signs 4 0x312032a921a9a285))).map Grid.toRows)
private def box17503_6_gram576_run16 : Option (Grid 11) := box17503_6_gram576_run16Rows.map Grid.ofRows
private theorem box17503_6_gram576_run16_eq : (box17503_6_gram576_run8.bind (run row17503Orientation.signs 4 0x312032a921a9a285)) = box17503_6_gram576_run16 := by decide +kernel

private theorem box17503_6_gram576_run : box17503_6_gram575_left.bind (run row17503Orientation.signs 20 0x312032a921a9a2859381a9418231321091a2a321a9802180a285823132109081218091a882a5a081) = box17503_6_gram576_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a9a2859381a9418231321091a2a321a9802180a285823132109081218091a882a5a081 box17503_6_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9a2859381a9418231321091a2a321a9802180 box17503_6_gram576_run8_eq (box17503_6_gram576_run16_eq))

def box17503_6_gram576 : Tree 11 := .close 20 0x312032a921a9a2859381a9418231321091a2a321a9802180a285823132109081218091a882a5a081
private theorem box17503_6_gram576_checked : box17503_6_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram575_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram576_run (by decide +kernel)

private def box17503_6_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram575_right.bind (run row17503Orientation.signs 8 0xa9806052215050a854a1a081a03153a891a851a884a1a381))).map Grid.toRows)
private def box17503_6_gram577_run0 : Option (Grid 11) := box17503_6_gram577_run0Rows.map Grid.ofRows
private theorem box17503_6_gram577_run0_eq : (box17503_6_gram575_right.bind (run row17503Orientation.signs 8 0xa9806052215050a854a1a081a03153a891a851a884a1a381)) = box17503_6_gram577_run0 := by decide +kernel

private def box17503_6_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram577_run0.bind (run row17503Orientation.signs 4 0xa9806052215050a8))).map Grid.toRows)
private def box17503_6_gram577_run8 : Option (Grid 11) := box17503_6_gram577_run8Rows.map Grid.ofRows
private theorem box17503_6_gram577_run8_eq : (box17503_6_gram577_run0.bind (run row17503Orientation.signs 4 0xa9806052215050a8)) = box17503_6_gram577_run8 := by decide +kernel

private theorem box17503_6_gram577_run : box17503_6_gram575_right.bind (run row17503Orientation.signs 12 0xa9806052215050a854a1a081a03153a891a851a884a1a381) = box17503_6_gram577_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa9806052215050a854a1a081a03153a891a851a884a1a381 box17503_6_gram577_run0_eq (box17503_6_gram577_run8_eq)

private def box17503_6_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram577_run8 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram577_left : Option (Grid 11) := box17503_6_gram577_leftRows.map Grid.ofRows
private theorem box17503_6_gram577_left_eq : splitChild? row17503Orientation.signs box17503_6_gram577_run8 0 0 1 8 (110973928951480) false = box17503_6_gram577_left := by decide +kernel

private def box17503_6_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram577_run8 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram577_right : Option (Grid 11) := box17503_6_gram577_rightRows.map Grid.ofRows
private theorem box17503_6_gram577_right_eq : splitChild? row17503Orientation.signs box17503_6_gram577_run8 0 0 1 8 (110973928951480) true = box17503_6_gram577_right := by decide +kernel

private def box17503_6_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram577_left.bind (run row17503Orientation.signs 8 0x2096609460848692905292819081408182a06480954384a192a14381a0814081a25180312180))).map Grid.toRows)
private def box17503_6_gram578_run0 : Option (Grid 11) := box17503_6_gram578_run0Rows.map Grid.ofRows
private theorem box17503_6_gram578_run0_eq : (box17503_6_gram577_left.bind (run row17503Orientation.signs 8 0x2096609460848692905292819081408182a06480954384a192a14381a0814081a25180312180)) = box17503_6_gram578_run0 := by decide +kernel

private def box17503_6_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram578_run0.bind (run row17503Orientation.signs 8 0x2096609460848692905292819081408182a064809543))).map Grid.toRows)
private def box17503_6_gram578_run8 : Option (Grid 11) := box17503_6_gram578_run8Rows.map Grid.ofRows
private theorem box17503_6_gram578_run8_eq : (box17503_6_gram578_run0.bind (run row17503Orientation.signs 8 0x2096609460848692905292819081408182a064809543)) = box17503_6_gram578_run8 := by decide +kernel

private def box17503_6_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram578_run8.bind (run row17503Orientation.signs 3 0x209660946084))).map Grid.toRows)
private def box17503_6_gram578_run16 : Option (Grid 11) := box17503_6_gram578_run16Rows.map Grid.ofRows
private theorem box17503_6_gram578_run16_eq : (box17503_6_gram578_run8.bind (run row17503Orientation.signs 3 0x209660946084)) = box17503_6_gram578_run16 := by decide +kernel

private theorem box17503_6_gram578_run : box17503_6_gram577_left.bind (run row17503Orientation.signs 19 0x2096609460848692905292819081408182a06480954384a192a14381a0814081a25180312180) = box17503_6_gram578_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x2096609460848692905292819081408182a06480954384a192a14381a0814081a25180312180 box17503_6_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x2096609460848692905292819081408182a064809543 box17503_6_gram578_run8_eq (box17503_6_gram578_run16_eq))

def box17503_6_gram578 : Tree 11 := .close 19 0x2096609460848692905292819081408182a06480954384a192a14381a0814081a25180312180
private theorem box17503_6_gram578_checked : box17503_6_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram577_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram578_run (by decide +kernel)

private def box17503_6_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram577_right.bind (run row17503Orientation.signs 8 0x8420429692a142a1a2514251a98064802180215091a851a884a140818031))).map Grid.toRows)
private def box17503_6_gram579_run0 : Option (Grid 11) := box17503_6_gram579_run0Rows.map Grid.ofRows
private theorem box17503_6_gram579_run0_eq : (box17503_6_gram577_right.bind (run row17503Orientation.signs 8 0x8420429692a142a1a2514251a98064802180215091a851a884a140818031)) = box17503_6_gram579_run0 := by decide +kernel

private def box17503_6_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram579_run0.bind (run row17503Orientation.signs 7 0x8420429692a142a1a2514251a980))).map Grid.toRows)
private def box17503_6_gram579_run8 : Option (Grid 11) := box17503_6_gram579_run8Rows.map Grid.ofRows
private theorem box17503_6_gram579_run8_eq : (box17503_6_gram579_run0.bind (run row17503Orientation.signs 7 0x8420429692a142a1a2514251a980)) = box17503_6_gram579_run8 := by decide +kernel

private theorem box17503_6_gram579_run : box17503_6_gram577_right.bind (run row17503Orientation.signs 15 0x8420429692a142a1a2514251a98064802180215091a851a884a140818031) = box17503_6_gram579_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8420429692a142a1a2514251a98064802180215091a851a884a140818031 box17503_6_gram579_run0_eq (box17503_6_gram579_run8_eq)

def box17503_6_gram579 : Tree 11 := .close 15 0x8420429692a142a1a2514251a98064802180215091a851a884a140818031
private theorem box17503_6_gram579_checked : box17503_6_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram577_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram579_run (by decide +kernel)

def box17503_6_gram577 : Tree 11 := .split 12 0xa9806052215050a854a1a081a03153a891a851a884a1a381 1 8 (110973928951480) box17503_6_gram578 box17503_6_gram579
private theorem box17503_6_gram577_checked : box17503_6_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram575_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram577_run box17503_6_gram577_left_eq box17503_6_gram577_right_eq box17503_6_gram578_checked box17503_6_gram579_checked

def box17503_6_gram575 : Tree 11 := .split 4 0x9031938191a451a4 8 10 (-133628207861628) box17503_6_gram576 box17503_6_gram577
private theorem box17503_6_gram575_checked : box17503_6_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram575_run box17503_6_gram575_left_eq box17503_6_gram575_right_eq box17503_6_gram576_checked box17503_6_gram577_checked

def box17503_6_gram569 : Tree 11 := .split 1 0x8031 1 10 (133628207861626) box17503_6_gram570 box17503_6_gram575
private theorem box17503_6_gram569_checked : box17503_6_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram568_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram569_run box17503_6_gram569_left_eq box17503_6_gram569_right_eq box17503_6_gram570_checked box17503_6_gram575_checked

private def box17503_6_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram568_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_6_gram580_run0 : Option (Grid 11) := box17503_6_gram580_run0Rows.map Grid.ofRows
private theorem box17503_6_gram580_run0_eq : (box17503_6_gram568_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_6_gram580_run0 := by decide +kernel

private theorem box17503_6_gram580_run : box17503_6_gram568_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_6_gram580_run0 :=
  box17503_6_gram580_run0_eq

private def box17503_6_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram580_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram580_left : Option (Grid 11) := box17503_6_gram580_leftRows.map Grid.ofRows
private theorem box17503_6_gram580_left_eq : splitChild? row17503Orientation.signs box17503_6_gram580_run0 0 0 1 10 (133628207861626) false = box17503_6_gram580_left := by decide +kernel

private def box17503_6_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram580_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram580_right : Option (Grid 11) := box17503_6_gram580_rightRows.map Grid.ofRows
private theorem box17503_6_gram580_right_eq : splitChild? row17503Orientation.signs box17503_6_gram580_run0 0 0 1 10 (133628207861626) true = box17503_6_gram580_right := by decide +kernel

private theorem box17503_6_gram581_run : box17503_6_gram580_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram580_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram580_left

private def box17503_6_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram580_left 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram581_left : Option (Grid 11) := box17503_6_gram581_leftRows.map Grid.ofRows
private theorem box17503_6_gram581_left_eq : splitChild? row17503Orientation.signs box17503_6_gram580_left 0 0 8 10 (-133628207861628) false = box17503_6_gram581_left := by decide +kernel

private def box17503_6_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram580_left 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram581_right : Option (Grid 11) := box17503_6_gram581_rightRows.map Grid.ofRows
private theorem box17503_6_gram581_right_eq : splitChild? row17503Orientation.signs box17503_6_gram580_left 0 0 8 10 (-133628207861628) true = box17503_6_gram581_right := by decide +kernel

private def box17503_6_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram581_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a853a891a851a882a5718387a184a1a381))).map Grid.toRows)
private def box17503_6_gram582_run0 : Option (Grid 11) := box17503_6_gram582_run0Rows.map Grid.ofRows
private theorem box17503_6_gram582_run0_eq : (box17503_6_gram581_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a853a891a851a882a5718387a184a1a381)) = box17503_6_gram582_run0 := by decide +kernel

private def box17503_6_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram582_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a8))).map Grid.toRows)
private def box17503_6_gram582_run8 : Option (Grid 11) := box17503_6_gram582_run8Rows.map Grid.ofRows
private theorem box17503_6_gram582_run8_eq : (box17503_6_gram582_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a8)) = box17503_6_gram582_run8 := by decide +kernel

private def box17503_6_gram582_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram582_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a153a85198))).map Grid.toRows)
private def box17503_6_gram582_run16 : Option (Grid 11) := box17503_6_gram582_run16Rows.map Grid.ofRows
private theorem box17503_6_gram582_run16_eq : (box17503_6_gram582_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a153a85198)) = box17503_6_gram582_run16 := by decide +kernel

private def box17503_6_gram582_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram582_run16.bind (run row17503Orientation.signs 3 0x5198954354a1))).map Grid.toRows)
private def box17503_6_gram582_run24 : Option (Grid 11) := box17503_6_gram582_run24Rows.map Grid.ofRows
private theorem box17503_6_gram582_run24_eq : (box17503_6_gram582_run16.bind (run row17503Orientation.signs 3 0x5198954354a1)) = box17503_6_gram582_run24 := by decide +kernel

private theorem box17503_6_gram582_run : box17503_6_gram581_left.bind (run row17503Orientation.signs 27 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a853a891a851a882a5718387a184a1a381) = box17503_6_gram582_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a853a891a851a882a5718387a184a1a381 box17503_6_gram582_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a8 box17503_6_gram582_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x5198954354a15198954354a15198954354a153a85198 box17503_6_gram582_run16_eq (box17503_6_gram582_run24_eq)))

private def box17503_6_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram582_run24 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram582_left : Option (Grid 11) := box17503_6_gram582_leftRows.map Grid.ofRows
private theorem box17503_6_gram582_left_eq : splitChild? row17503Orientation.signs box17503_6_gram582_run24 0 0 1 8 (135617603363148) false = box17503_6_gram582_left := by decide +kernel

private def box17503_6_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram582_run24 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram582_right : Option (Grid 11) := box17503_6_gram582_rightRows.map Grid.ofRows
private theorem box17503_6_gram582_right_eq : splitChild? row17503Orientation.signs box17503_6_gram582_run24 0 0 1 8 (135617603363148) true = box17503_6_gram582_right := by decide +kernel

private def box17503_6_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram582_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a1a25172512180215051989543504397a175a154a14381408153a851a884a1a3818031))).map Grid.toRows)
private def box17503_6_gram583_run0 : Option (Grid 11) := box17503_6_gram583_run0Rows.map Grid.ofRows
private theorem box17503_6_gram583_run0_eq : (box17503_6_gram582_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a1a25172512180215051989543504397a175a154a14381408153a851a884a1a3818031)) = box17503_6_gram583_run0 := by decide +kernel

private def box17503_6_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram583_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a1a25172512180215051989543504397a175a1))).map Grid.toRows)
private def box17503_6_gram583_run8 : Option (Grid 11) := box17503_6_gram583_run8Rows.map Grid.ofRows
private theorem box17503_6_gram583_run8_eq : (box17503_6_gram583_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927692a1a25172512180215051989543504397a175a1)) = box17503_6_gram583_run8 := by decide +kernel

private def box17503_6_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram583_run8.bind (run row17503Orientation.signs 7 0x219882a721a77296927692a1a251))).map Grid.toRows)
private def box17503_6_gram583_run16 : Option (Grid 11) := box17503_6_gram583_run16Rows.map Grid.ofRows
private theorem box17503_6_gram583_run16_eq : (box17503_6_gram583_run8.bind (run row17503Orientation.signs 7 0x219882a721a77296927692a1a251)) = box17503_6_gram583_run16 := by decide +kernel

private theorem box17503_6_gram583_run : box17503_6_gram582_left.bind (run row17503Orientation.signs 23 0x219882a721a77296927692a1a25172512180215051989543504397a175a154a14381408153a851a884a1a3818031) = box17503_6_gram583_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x219882a721a77296927692a1a25172512180215051989543504397a175a154a14381408153a851a884a1a3818031 box17503_6_gram583_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x219882a721a77296927692a1a25172512180215051989543504397a175a1 box17503_6_gram583_run8_eq (box17503_6_gram583_run16_eq))

def box17503_6_gram583 : Tree 11 := .close 23 0x219882a721a77296927692a1a25172512180215051989543504397a175a154a14381408153a851a884a1a3818031
private theorem box17503_6_gram583_checked : box17503_6_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram582_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram583_run (by decide +kernel)

private def box17503_6_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram582_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031))).map Grid.toRows)
private def box17503_6_gram584_run0 : Option (Grid 11) := box17503_6_gram584_run0Rows.map Grid.ofRows
private theorem box17503_6_gram584_run0_eq : (box17503_6_gram582_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031)) = box17503_6_gram584_run0 := by decide +kernel

private def box17503_6_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram584_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a098718395435043))).map Grid.toRows)
private def box17503_6_gram584_run8 : Option (Grid 11) := box17503_6_gram584_run8Rows.map Grid.ofRows
private theorem box17503_6_gram584_run8_eq : (box17503_6_gram584_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a098718395435043)) = box17503_6_gram584_run8 := by decide +kernel

private def box17503_6_gram584_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram584_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a9412150))).map Grid.toRows)
private def box17503_6_gram584_run16 : Option (Grid 11) := box17503_6_gram584_run16Rows.map Grid.ofRows
private theorem box17503_6_gram584_run16_eq : (box17503_6_gram584_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a9412150)) = box17503_6_gram584_run16 := by decide +kernel

private def box17503_6_gram584_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram584_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_6_gram584_run24 : Option (Grid 11) := box17503_6_gram584_run24Rows.map Grid.ofRows
private theorem box17503_6_gram584_run24_eq : (box17503_6_gram584_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_6_gram584_run24 := by decide +kernel

private theorem box17503_6_gram584_run : box17503_6_gram582_right.bind (run row17503Orientation.signs 27 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031) = box17503_6_gram584_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031 box17503_6_gram584_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a098718395435043 box17503_6_gram584_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9927697a19381a371a2517251a9412150 box17503_6_gram584_run16_eq (box17503_6_gram584_run24_eq)))

def box17503_6_gram584 : Tree 11 := .close 27 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031
private theorem box17503_6_gram584_checked : box17503_6_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram582_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram584_run (by decide +kernel)

def box17503_6_gram582 : Tree 11 := .split 27 0x5198954354a15198954354a15198954354a153a85198954354a193814381a371a941903175a853a891a851a882a5718387a184a1a381 1 8 (135617603363148) box17503_6_gram583 box17503_6_gram584
private theorem box17503_6_gram582_checked : box17503_6_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram581_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram582_run box17503_6_gram582_left_eq box17503_6_gram582_right_eq box17503_6_gram583_checked box17503_6_gram584_checked

private def box17503_6_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram581_right.bind (run row17503Orientation.signs 2 0x903191a8))).map Grid.toRows)
private def box17503_6_gram585_run0 : Option (Grid 11) := box17503_6_gram585_run0Rows.map Grid.ofRows
private theorem box17503_6_gram585_run0_eq : (box17503_6_gram581_right.bind (run row17503Orientation.signs 2 0x903191a8)) = box17503_6_gram585_run0 := by decide +kernel

private theorem box17503_6_gram585_run : box17503_6_gram581_right.bind (run row17503Orientation.signs 2 0x903191a8) = box17503_6_gram585_run0 :=
  box17503_6_gram585_run0_eq

private def box17503_6_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram585_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram585_left : Option (Grid 11) := box17503_6_gram585_leftRows.map Grid.ofRows
private theorem box17503_6_gram585_left_eq : splitChild? row17503Orientation.signs box17503_6_gram585_run0 0 0 1 8 (135617603363148) false = box17503_6_gram585_left := by decide +kernel

private def box17503_6_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram585_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram585_right : Option (Grid 11) := box17503_6_gram585_rightRows.map Grid.ofRows
private theorem box17503_6_gram585_right_eq : splitChild? row17503Orientation.signs box17503_6_gram585_run0 0 0 1 8 (135617603363148) true = box17503_6_gram585_right := by decide +kernel

private def box17503_6_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram585_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180215051a850a884a140a1a08190818031))).map Grid.toRows)
private def box17503_6_gram586_run0 : Option (Grid 11) := box17503_6_gram586_run0Rows.map Grid.ofRows
private theorem box17503_6_gram586_run0_eq : (box17503_6_gram585_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180215051a850a884a140a1a08190818031)) = box17503_6_gram586_run0 := by decide +kernel

private def box17503_6_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram586_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180))).map Grid.toRows)
private def box17503_6_gram586_run8 : Option (Grid 11) := box17503_6_gram586_run8Rows.map Grid.ofRows
private theorem box17503_6_gram586_run8_eq : (box17503_6_gram586_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180)) = box17503_6_gram586_run8 := by decide +kernel

private def box17503_6_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram586_run8.bind (run row17503Orientation.signs 7 0x4098809490a2905292a1a9419180))).map Grid.toRows)
private def box17503_6_gram586_run16 : Option (Grid 11) := box17503_6_gram586_run16Rows.map Grid.ofRows
private theorem box17503_6_gram586_run16_eq : (box17503_6_gram586_run8.bind (run row17503Orientation.signs 7 0x4098809490a2905292a1a9419180)) = box17503_6_gram586_run16 := by decide +kernel

private theorem box17503_6_gram586_run : box17503_6_gram585_left.bind (run row17503Orientation.signs 23 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180215051a850a884a140a1a08190818031) = box17503_6_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180215051a850a884a140a1a08190818031 box17503_6_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180 box17503_6_gram586_run8_eq (box17503_6_gram586_run16_eq))

def box17503_6_gram586 : Tree 11 := .close 23 0x4098809490a2905292a1a9419180a285905292a1a25182a0a98095802180215051a850a884a140a1a08190818031
private theorem box17503_6_gram586_checked : box17503_6_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram585_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram586_run (by decide +kernel)

private def box17503_6_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram585_right.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a94153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_6_gram587_run0 : Option (Grid 11) := box17503_6_gram587_run0Rows.map Grid.ofRows
private theorem box17503_6_gram587_run0_eq : (box17503_6_gram585_right.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a94153a891a851a8718387a184a1a3818031)) = box17503_6_gram587_run0 := by decide +kernel

private def box17503_6_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram587_run0.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a941))).map Grid.toRows)
private def box17503_6_gram587_run8 : Option (Grid 11) := box17503_6_gram587_run8Rows.map Grid.ofRows
private theorem box17503_6_gram587_run8_eq : (box17503_6_gram587_run0.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a941)) = box17503_6_gram587_run8 := by decide +kernel

private def box17503_6_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram587_run8.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a79543))).map Grid.toRows)
private def box17503_6_gram587_run16 : Option (Grid 11) := box17503_6_gram587_run16Rows.map Grid.ofRows
private theorem box17503_6_gram587_run16_eq : (box17503_6_gram587_run8.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a79543)) = box17503_6_gram587_run16 := by decide +kernel

private def box17503_6_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram587_run16.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a251725142512150))).map Grid.toRows)
private def box17503_6_gram587_run24 : Option (Grid 11) := box17503_6_gram587_run24Rows.map Grid.ofRows
private theorem box17503_6_gram587_run24_eq : (box17503_6_gram587_run16.bind (run row17503Orientation.signs 8 0x439292a142802130321021a942969276425392a1a251725142512150)) = box17503_6_gram587_run24 := by decide +kernel

private def box17503_6_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram587_run24.bind (run row17503Orientation.signs 6 0x439292a142802130321021a9))).map Grid.toRows)
private def box17503_6_gram587_run32 : Option (Grid 11) := box17503_6_gram587_run32Rows.map Grid.ofRows
private theorem box17503_6_gram587_run32_eq : (box17503_6_gram587_run24.bind (run row17503Orientation.signs 6 0x439292a142802130321021a9)) = box17503_6_gram587_run32 := by decide +kernel

private theorem box17503_6_gram587_run : box17503_6_gram585_right.bind (run row17503Orientation.signs 38 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a94153a891a851a8718387a184a1a3818031) = box17503_6_gram587_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a94153a891a851a8718387a184a1a3818031 box17503_6_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a941 box17503_6_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a79543 box17503_6_gram587_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x439292a142802130321021a942969276425392a1a251725142512150 box17503_6_gram587_run24_eq (box17503_6_gram587_run32_eq))))

def box17503_6_gram587 : Tree 11 := .close 38 0x439292a142802130321021a942969276425392a1a25172514251215051989543504375a154a1519864a7954397a174a154a17481938143814081a94153a891a851a8718387a184a1a3818031
private theorem box17503_6_gram587_checked : box17503_6_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram585_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram587_run (by decide +kernel)

def box17503_6_gram585 : Tree 11 := .split 2 0x903191a8 1 8 (135617603363148) box17503_6_gram586 box17503_6_gram587
private theorem box17503_6_gram585_checked : box17503_6_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram581_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram585_run box17503_6_gram585_left_eq box17503_6_gram585_right_eq box17503_6_gram586_checked box17503_6_gram587_checked

def box17503_6_gram581 : Tree 11 := .split 0 0x0 8 10 (-133628207861628) box17503_6_gram582 box17503_6_gram585
private theorem box17503_6_gram581_checked : box17503_6_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram580_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram581_run box17503_6_gram581_left_eq box17503_6_gram581_right_eq box17503_6_gram582_checked box17503_6_gram585_checked

private def box17503_6_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram580_right.bind (run row17503Orientation.signs 8 0x53a893814381a371903175a891a891a451a4718387a184a1))).map Grid.toRows)
private def box17503_6_gram588_run0 : Option (Grid 11) := box17503_6_gram588_run0Rows.map Grid.ofRows
private theorem box17503_6_gram588_run0_eq : (box17503_6_gram580_right.bind (run row17503Orientation.signs 8 0x53a893814381a371903175a891a891a451a4718387a184a1)) = box17503_6_gram588_run0 := by decide +kernel

private def box17503_6_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram588_run0.bind (run row17503Orientation.signs 4 0x53a893814381a371))).map Grid.toRows)
private def box17503_6_gram588_run8 : Option (Grid 11) := box17503_6_gram588_run8Rows.map Grid.ofRows
private theorem box17503_6_gram588_run8_eq : (box17503_6_gram588_run0.bind (run row17503Orientation.signs 4 0x53a893814381a371)) = box17503_6_gram588_run8 := by decide +kernel

private theorem box17503_6_gram588_run : box17503_6_gram580_right.bind (run row17503Orientation.signs 12 0x53a893814381a371903175a891a891a451a4718387a184a1) = box17503_6_gram588_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x53a893814381a371903175a891a891a451a4718387a184a1 box17503_6_gram588_run0_eq (box17503_6_gram588_run8_eq)

private def box17503_6_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram588_run8 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram588_left : Option (Grid 11) := box17503_6_gram588_leftRows.map Grid.ofRows
private theorem box17503_6_gram588_left_eq : splitChild? row17503Orientation.signs box17503_6_gram588_run8 0 0 8 10 (-133628207861628) false = box17503_6_gram588_left := by decide +kernel

private def box17503_6_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram588_run8 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram588_right : Option (Grid 11) := box17503_6_gram588_rightRows.map Grid.ofRows
private theorem box17503_6_gram588_right_eq : splitChild? row17503Orientation.signs box17503_6_gram588_run8 0 0 8 10 (-133628207861628) true = box17503_6_gram588_right := by decide +kernel

private def box17503_6_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram588_left.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a851a85198a28595a37483718387a1a981))).map Grid.toRows)
private def box17503_6_gram589_run0 : Option (Grid 11) := box17503_6_gram589_run0Rows.map Grid.ofRows
private theorem box17503_6_gram589_run0_eq : (box17503_6_gram588_left.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a851a85198a28595a37483718387a1a981)) = box17503_6_gram589_run0 := by decide +kernel

private def box17503_6_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram589_run0.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a8))).map Grid.toRows)
private def box17503_6_gram589_run8 : Option (Grid 11) := box17503_6_gram589_run8Rows.map Grid.ofRows
private theorem box17503_6_gram589_run8_eq : (box17503_6_gram589_run0.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a8)) = box17503_6_gram589_run8 := by decide +kernel

private def box17503_6_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram589_run8.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a1))).map Grid.toRows)
private def box17503_6_gram589_run16 : Option (Grid 11) := box17503_6_gram589_run16Rows.map Grid.ofRows
private theorem box17503_6_gram589_run16_eq : (box17503_6_gram589_run8.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a1)) = box17503_6_gram589_run16 := by decide +kernel

private def box17503_6_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram589_run16.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a19271))).map Grid.toRows)
private def box17503_6_gram589_run24 : Option (Grid 11) := box17503_6_gram589_run24Rows.map Grid.ofRows
private theorem box17503_6_gram589_run24_eq : (box17503_6_gram589_run16.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a19271)) = box17503_6_gram589_run24 := by decide +kernel

private def box17503_6_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram589_run24.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130))).map Grid.toRows)
private def box17503_6_gram589_run32 : Option (Grid 11) := box17503_6_gram589_run32Rows.map Grid.ofRows
private theorem box17503_6_gram589_run32_eq : (box17503_6_gram589_run24.bind (run row17503Orientation.signs 8 0x974292a142a1a2917291a27192717261a251725197212130)) = box17503_6_gram589_run32 := by decide +kernel

private def box17503_6_gram589_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram589_run32.bind (run row17503Orientation.signs 4 0x974292a142a1a291))).map Grid.toRows)
private def box17503_6_gram589_run40 : Option (Grid 11) := box17503_6_gram589_run40Rows.map Grid.ofRows
private theorem box17503_6_gram589_run40_eq : (box17503_6_gram589_run32.bind (run row17503Orientation.signs 4 0x974292a142a1a291)) = box17503_6_gram589_run40 := by decide +kernel

private theorem box17503_6_gram589_run : box17503_6_gram588_left.bind (run row17503Orientation.signs 44 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a851a85198a28595a37483718387a1a981) = box17503_6_gram589_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a851a85198a28595a37483718387a1a981 box17503_6_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a8 box17503_6_gram589_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a1 box17503_6_gram589_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a19271 box17503_6_gram589_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x974292a142a1a2917291a27192717261a251725197212130 box17503_6_gram589_run32_eq (box17503_6_gram589_run40_eq)))))

def box17503_6_gram589 : Tree 11 := .close 44 0x974292a142a1a2917291a27192717261a251725197212130321032a921a992764276619475a1927172514251519864a7729695a397a175a174a154a192a197819381a371a94191a851a85198a28595a37483718387a1a981
private theorem box17503_6_gram589_checked : box17503_6_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram589_run (by decide +kernel)

private def box17503_6_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram588_right.bind (run row17503Orientation.signs 8 0x75a154a15198954354a15198954354a1a94153a891a851a8))).map Grid.toRows)
private def box17503_6_gram590_run0 : Option (Grid 11) := box17503_6_gram590_run0Rows.map Grid.ofRows
private theorem box17503_6_gram590_run0_eq : (box17503_6_gram588_right.bind (run row17503Orientation.signs 8 0x75a154a15198954354a15198954354a1a94153a891a851a8)) = box17503_6_gram590_run0 := by decide +kernel

private def box17503_6_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram590_run0.bind (run row17503Orientation.signs 4 0x75a154a151989543))).map Grid.toRows)
private def box17503_6_gram590_run8 : Option (Grid 11) := box17503_6_gram590_run8Rows.map Grid.ofRows
private theorem box17503_6_gram590_run8_eq : (box17503_6_gram590_run0.bind (run row17503Orientation.signs 4 0x75a154a151989543)) = box17503_6_gram590_run8 := by decide +kernel

private theorem box17503_6_gram590_run : box17503_6_gram588_right.bind (run row17503Orientation.signs 12 0x75a154a15198954354a15198954354a1a94153a891a851a8) = box17503_6_gram590_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x75a154a15198954354a15198954354a1a94153a891a851a8 box17503_6_gram590_run0_eq (box17503_6_gram590_run8_eq)

private def box17503_6_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram590_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram590_left : Option (Grid 11) := box17503_6_gram590_leftRows.map Grid.ofRows
private theorem box17503_6_gram590_left_eq : splitChild? row17503Orientation.signs box17503_6_gram590_run8 0 0 1 8 (135617603363148) false = box17503_6_gram590_left := by decide +kernel

private def box17503_6_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram590_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram590_right : Option (Grid 11) := box17503_6_gram590_rightRows.map Grid.ofRows
private theorem box17503_6_gram590_right_eq : splitChild? row17503Orientation.signs box17503_6_gram590_run8 0 0 1 8 (135617603363148) true = box17503_6_gram590_right := by decide +kernel

private def box17503_6_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram590_left.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183954387a184a1a3819381438190818031))).map Grid.toRows)
private def box17503_6_gram591_run0 : Option (Grid 11) := box17503_6_gram591_run0Rows.map Grid.ofRows
private theorem box17503_6_gram591_run0_eq : (box17503_6_gram590_left.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183954387a184a1a3819381438190818031)) = box17503_6_gram591_run0 := by decide +kernel

private def box17503_6_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram591_run0.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183))).map Grid.toRows)
private def box17503_6_gram591_run8 : Option (Grid 11) := box17503_6_gram591_run8Rows.map Grid.ofRows
private theorem box17503_6_gram591_run8_eq : (box17503_6_gram591_run0.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183)) = box17503_6_gram591_run8 := by decide +kernel

private def box17503_6_gram591_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram591_run8.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a1))).map Grid.toRows)
private def box17503_6_gram591_run16 : Option (Grid 11) := box17503_6_gram591_run16Rows.map Grid.ofRows
private theorem box17503_6_gram591_run16_eq : (box17503_6_gram591_run8.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a1)) = box17503_6_gram591_run16 := by decide +kernel

private def box17503_6_gram591_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram591_run16.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280))).map Grid.toRows)
private def box17503_6_gram591_run24 : Option (Grid 11) := box17503_6_gram591_run24Rows.map Grid.ofRows
private theorem box17503_6_gram591_run24_eq : (box17503_6_gram591_run16.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280)) = box17503_6_gram591_run24 := by decide +kernel

private def box17503_6_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram591_run24.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140))).map Grid.toRows)
private def box17503_6_gram591_run32 : Option (Grid 11) := box17503_6_gram591_run32Rows.map Grid.ofRows
private theorem box17503_6_gram591_run32_eq : (box17503_6_gram591_run24.bind (run row17503Orientation.signs 8 0x8064409386926092905292a1a251823121802140)) = box17503_6_gram591_run32 := by decide +kernel

private def box17503_6_gram591_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram591_run32.bind (run row17503Orientation.signs 2 0x80644093))).map Grid.toRows)
private def box17503_6_gram591_run40 : Option (Grid 11) := box17503_6_gram591_run40Rows.map Grid.ofRows
private theorem box17503_6_gram591_run40_eq : (box17503_6_gram591_run32.bind (run row17503Orientation.signs 2 0x80644093)) = box17503_6_gram591_run40 := by decide +kernel

private theorem box17503_6_gram591_run : box17503_6_gram590_left.bind (run row17503Orientation.signs 42 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183954387a184a1a3819381438190818031) = box17503_6_gram591_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183954387a184a1a3819381438190818031 box17503_6_gram591_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183 box17503_6_gram591_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a1 box17503_6_gram591_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280 box17503_6_gram591_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8064409386926092905292a1a251823121802140 box17503_6_gram591_run32_eq (box17503_6_gram591_run40_eq)))))

def box17503_6_gram591 : Tree 11 := .close 42 0x8064409386926092905292a1a251823121802140321021a99276605292a1a25172514280215051984253a9439543504397a175a154a143814081425153a851a851987183954387a184a1a3819381438190818031
private theorem box17503_6_gram591_checked : box17503_6_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram590_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram591_run (by decide +kernel)

private def box17503_6_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram590_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a851987183954387a150a14381a0818031))).map Grid.toRows)
private def box17503_6_gram592_run0 : Option (Grid 11) := box17503_6_gram592_run0Rows.map Grid.ofRows
private theorem box17503_6_gram592_run0_eq : (box17503_6_gram590_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a851987183954387a150a14381a0818031)) = box17503_6_gram592_run0 := by decide +kernel

private def box17503_6_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram592_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a8))).map Grid.toRows)
private def box17503_6_gram592_run8 : Option (Grid 11) := box17503_6_gram592_run8Rows.map Grid.ofRows
private theorem box17503_6_gram592_run8_eq : (box17503_6_gram592_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a8)) = box17503_6_gram592_run8 := by decide +kernel

private def box17503_6_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram592_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381))).map Grid.toRows)
private def box17503_6_gram592_run16 : Option (Grid 11) := box17503_6_gram592_run16Rows.map Grid.ofRows
private theorem box17503_6_gram592_run16_eq : (box17503_6_gram592_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381)) = box17503_6_gram592_run16 := by decide +kernel

private theorem box17503_6_gram592_run : box17503_6_gram590_right.bind (run row17503Orientation.signs 22 0x321032a921a9927697a19381a371a2517251a941215091a851a850a851987183954387a150a14381a0818031) = box17503_6_gram592_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a19381a371a2517251a941215091a851a850a851987183954387a150a14381a0818031 box17503_6_gram592_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a19381a371a2517251a941215091a851a850a8 box17503_6_gram592_run8_eq (box17503_6_gram592_run16_eq))

def box17503_6_gram592 : Tree 11 := .close 22 0x321032a921a9927697a19381a371a2517251a941215091a851a850a851987183954387a150a14381a0818031
private theorem box17503_6_gram592_checked : box17503_6_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram590_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram592_run (by decide +kernel)

def box17503_6_gram590 : Tree 11 := .split 12 0x75a154a15198954354a15198954354a1a94153a891a851a8 1 8 (135617603363148) box17503_6_gram591 box17503_6_gram592
private theorem box17503_6_gram590_checked : box17503_6_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram588_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram590_run box17503_6_gram590_left_eq box17503_6_gram590_right_eq box17503_6_gram591_checked box17503_6_gram592_checked

def box17503_6_gram588 : Tree 11 := .split 12 0x53a893814381a371903175a891a891a451a4718387a184a1 8 10 (-133628207861628) box17503_6_gram589 box17503_6_gram590
private theorem box17503_6_gram588_checked : box17503_6_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram580_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram588_run box17503_6_gram588_left_eq box17503_6_gram588_right_eq box17503_6_gram589_checked box17503_6_gram590_checked

def box17503_6_gram580 : Tree 11 := .split 1 0x9381 1 10 (133628207861626) box17503_6_gram581 box17503_6_gram588
private theorem box17503_6_gram580_checked : box17503_6_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram568_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram580_run box17503_6_gram580_left_eq box17503_6_gram580_right_eq box17503_6_gram581_checked box17503_6_gram588_checked

def box17503_6_gram568 : Tree 11 := .split 2 0x82a5a285 1 8 (123295766157314) box17503_6_gram569 box17503_6_gram580
theorem box17503_6_gram568_checked : box17503_6_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram567_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram568_run box17503_6_gram568_left_eq box17503_6_gram568_right_eq box17503_6_gram569_checked box17503_6_gram580_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
