module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram702_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_10_gram703_run0 : Option (Grid 11) := box17503_10_gram703_run0Rows.map Grid.ofRows
private theorem box17503_10_gram703_run0_eq : (box17503_10_gram702_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_10_gram703_run0 := by decide +kernel

private theorem box17503_10_gram703_run : box17503_10_gram702_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_10_gram703_run0 :=
  box17503_10_gram703_run0_eq

private def box17503_10_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram703_run0 0 0 8 10 (-173895602054987) false).map Grid.toRows)
private def box17503_10_gram703_left : Option (Grid 11) := box17503_10_gram703_leftRows.map Grid.ofRows
private theorem box17503_10_gram703_left_eq : splitChild? row17503Orientation.signs box17503_10_gram703_run0 0 0 8 10 (-173895602054987) false = box17503_10_gram703_left := by decide +kernel

private def box17503_10_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram703_run0 0 0 8 10 (-173895602054987) true).map Grid.toRows)
private def box17503_10_gram703_right : Option (Grid 11) := box17503_10_gram703_rightRows.map Grid.ofRows
private theorem box17503_10_gram703_right_eq : splitChild? row17503Orientation.signs box17503_10_gram703_run0 0 0 8 10 (-173895602054987) true = box17503_10_gram703_right := by decide +kernel

private def box17503_10_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram703_left.bind (run row17503Orientation.signs 5 0x90a1a941903191a8a081))).map Grid.toRows)
private def box17503_10_gram704_run0 : Option (Grid 11) := box17503_10_gram704_run0Rows.map Grid.ofRows
private theorem box17503_10_gram704_run0_eq : (box17503_10_gram703_left.bind (run row17503Orientation.signs 5 0x90a1a941903191a8a081)) = box17503_10_gram704_run0 := by decide +kernel

private theorem box17503_10_gram704_run : box17503_10_gram703_left.bind (run row17503Orientation.signs 5 0x90a1a941903191a8a081) = box17503_10_gram704_run0 :=
  box17503_10_gram704_run0_eq

private def box17503_10_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram704_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram704_left : Option (Grid 11) := box17503_10_gram704_leftRows.map Grid.ofRows
private theorem box17503_10_gram704_left_eq : splitChild? row17503Orientation.signs box17503_10_gram704_run0 0 0 1 8 (126034387028458) false = box17503_10_gram704_left := by decide +kernel

private def box17503_10_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram704_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram704_right : Option (Grid 11) := box17503_10_gram704_rightRows.map Grid.ofRows
private theorem box17503_10_gram704_right_eq : splitChild? row17503Orientation.signs box17503_10_gram704_run0 0 0 1 8 (126034387028458) true = box17503_10_gram704_right := by decide +kernel

private def box17503_10_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram704_left.bind (run row17503Orientation.signs 7 0x64a9a041a980a081908140818031))).map Grid.toRows)
private def box17503_10_gram705_run0 : Option (Grid 11) := box17503_10_gram705_run0Rows.map Grid.ofRows
private theorem box17503_10_gram705_run0_eq : (box17503_10_gram704_left.bind (run row17503Orientation.signs 7 0x64a9a041a980a081908140818031)) = box17503_10_gram705_run0 := by decide +kernel

private theorem box17503_10_gram705_run : box17503_10_gram704_left.bind (run row17503Orientation.signs 7 0x64a9a041a980a081908140818031) = box17503_10_gram705_run0 :=
  box17503_10_gram705_run0_eq

private def box17503_10_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram705_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram705_left : Option (Grid 11) := box17503_10_gram705_leftRows.map Grid.ofRows
private theorem box17503_10_gram705_left_eq : splitChild? row17503Orientation.signs box17503_10_gram705_run0 0 0 1 10 (111268983051703) false = box17503_10_gram705_left := by decide +kernel

private def box17503_10_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram705_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram705_right : Option (Grid 11) := box17503_10_gram705_rightRows.map Grid.ofRows
private theorem box17503_10_gram705_right_eq : splitChild? row17503Orientation.signs box17503_10_gram705_run0 0 0 1 10 (111268983051703) true = box17503_10_gram705_right := by decide +kernel

private def box17503_10_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram705_left.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a980718387a184a1a041))).map Grid.toRows)
private def box17503_10_gram706_run0 : Option (Grid 11) := box17503_10_gram706_run0Rows.map Grid.ofRows
private theorem box17503_10_gram706_run0_eq : (box17503_10_gram705_left.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a980718387a184a1a041)) = box17503_10_gram706_run0 := by decide +kernel

private def box17503_10_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram706_run0.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a1))).map Grid.toRows)
private def box17503_10_gram706_run8 : Option (Grid 11) := box17503_10_gram706_run8Rows.map Grid.ofRows
private theorem box17503_10_gram706_run8_eq : (box17503_10_gram706_run0.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a1)) = box17503_10_gram706_run8 := by decide +kernel

private def box17503_10_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram706_run8.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210))).map Grid.toRows)
private def box17503_10_gram706_run16 : Option (Grid 11) := box17503_10_gram706_run16Rows.map Grid.ofRows
private theorem box17503_10_gram706_run16_eq : (box17503_10_gram706_run8.bind (run row17503Orientation.signs 8 0x321032a821a72187729682a5a385a285824392a1a2714210)) = box17503_10_gram706_run16 := by decide +kernel

private def box17503_10_gram706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram706_run16.bind (run row17503Orientation.signs 4 0x321032a821a72187))).map Grid.toRows)
private def box17503_10_gram706_run24 : Option (Grid 11) := box17503_10_gram706_run24Rows.map Grid.ofRows
private theorem box17503_10_gram706_run24_eq : (box17503_10_gram706_run16.bind (run row17503Orientation.signs 4 0x321032a821a72187)) = box17503_10_gram706_run24 := by decide +kernel

private theorem box17503_10_gram706_run : box17503_10_gram705_left.bind (run row17503Orientation.signs 28 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a980718387a184a1a041) = box17503_10_gram706_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a980718387a184a1a041 box17503_10_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a1 box17503_10_gram706_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a821a72187729682a5a385a285824392a1a2714210 box17503_10_gram706_run16_eq (box17503_10_gram706_run24_eq)))

def box17503_10_gram706 : Tree 11 := .close 28 0x321032a821a72187729682a5a385a285824392a1a2714210321053a872964296a38592a1218097a14381a37121a0a980718387a184a1a041
private theorem box17503_10_gram706_checked : box17503_10_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram705_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram706_run (by decide +kernel)

private def box17503_10_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram705_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a121a0a98091a891a4718387a1a081))).map Grid.toRows)
private def box17503_10_gram707_run0 : Option (Grid 11) := box17503_10_gram707_run0Rows.map Grid.ofRows
private theorem box17503_10_gram707_run0_eq : (box17503_10_gram705_right.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a121a0a98091a891a4718387a1a081)) = box17503_10_gram707_run0 := by decide +kernel

private def box17503_10_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram707_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a1))).map Grid.toRows)
private def box17503_10_gram707_run8 : Option (Grid 11) := box17503_10_gram707_run8Rows.map Grid.ofRows
private theorem box17503_10_gram707_run8_eq : (box17503_10_gram707_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a28592a1a27182717261218061a97296619497a1)) = box17503_10_gram707_run8 := by decide +kernel

private def box17503_10_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram707_run8.bind (run row17503Orientation.signs 6 0x21a72187729682a5a28592a1))).map Grid.toRows)
private def box17503_10_gram707_run16 : Option (Grid 11) := box17503_10_gram707_run16Rows.map Grid.ofRows
private theorem box17503_10_gram707_run16_eq : (box17503_10_gram707_run8.bind (run row17503Orientation.signs 6 0x21a72187729682a5a28592a1)) = box17503_10_gram707_run16 := by decide +kernel

private theorem box17503_10_gram707_run : box17503_10_gram705_right.bind (run row17503Orientation.signs 22 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a121a0a98091a891a4718387a1a081) = box17503_10_gram707_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a121a0a98091a891a4718387a1a081 box17503_10_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a72187729682a5a28592a1a27182717261218061a97296619497a1 box17503_10_gram707_run8_eq (box17503_10_gram707_run16_eq))

def box17503_10_gram707 : Tree 11 := .close 22 0x21a72187729682a5a28592a1a27182717261218061a97296619497a192a121a0a98091a891a4718387a1a081
private theorem box17503_10_gram707_checked : box17503_10_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram705_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram707_run (by decide +kernel)

def box17503_10_gram705 : Tree 11 := .split 7 0x64a9a041a980a081908140818031 1 10 (111268983051703) box17503_10_gram706 box17503_10_gram707
private theorem box17503_10_gram705_checked : box17503_10_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram704_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram705_run box17503_10_gram705_left_eq box17503_10_gram705_right_eq box17503_10_gram706_checked box17503_10_gram707_checked

private def box17503_10_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram704_right.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8a398718387a184a19381a08190818031))).map Grid.toRows)
private def box17503_10_gram708_run0 : Option (Grid 11) := box17503_10_gram708_run0Rows.map Grid.ofRows
private theorem box17503_10_gram708_run0_eq : (box17503_10_gram704_right.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8a398718387a184a19381a08190818031)) = box17503_10_gram708_run0 := by decide +kernel

private def box17503_10_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram708_run0.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8))).map Grid.toRows)
private def box17503_10_gram708_run8 : Option (Grid 11) := box17503_10_gram708_run8Rows.map Grid.ofRows
private theorem box17503_10_gram708_run8_eq : (box17503_10_gram708_run0.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8)) = box17503_10_gram708_run8 := by decide +kernel

private def box17503_10_gram708_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram708_run8.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a098))).map Grid.toRows)
private def box17503_10_gram708_run16 : Option (Grid 11) := box17503_10_gram708_run16Rows.map Grid.ofRows
private theorem box17503_10_gram708_run16_eq : (box17503_10_gram708_run8.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a098)) = box17503_10_gram708_run16 := by decide +kernel

private def box17503_10_gram708_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram708_run16.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a1))).map Grid.toRows)
private def box17503_10_gram708_run24 : Option (Grid 11) := box17503_10_gram708_run24Rows.map Grid.ofRows
private theorem box17503_10_gram708_run24_eq : (box17503_10_gram708_run16.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a1)) = box17503_10_gram708_run24 := by decide +kernel

private def box17503_10_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram708_run24.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a671))).map Grid.toRows)
private def box17503_10_gram708_run32 : Option (Grid 11) := box17503_10_gram708_run32Rows.map Grid.ofRows
private theorem box17503_10_gram708_run32_eq : (box17503_10_gram708_run24.bind (run row17503Orientation.signs 8 0xa852a271826172618690218061a982a5a28582436052a671)) = box17503_10_gram708_run32 := by decide +kernel

private def box17503_10_gram708_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram708_run32.bind (run row17503Orientation.signs 4 0xa852a27182617261))).map Grid.toRows)
private def box17503_10_gram708_run40 : Option (Grid 11) := box17503_10_gram708_run40Rows.map Grid.ofRows
private theorem box17503_10_gram708_run40_eq : (box17503_10_gram708_run32.bind (run row17503Orientation.signs 4 0xa852a27182617261)) = box17503_10_gram708_run40 := by decide +kernel

private theorem box17503_10_gram708_run : box17503_10_gram704_right.bind (run row17503Orientation.signs 44 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8a398718387a184a19381a08190818031) = box17503_10_gram708_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8a398718387a184a19381a08190818031 box17503_10_gram708_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8 box17503_10_gram708_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a098 box17503_10_gram708_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a1 box17503_10_gram708_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a271826172618690218061a982a5a28582436052a671 box17503_10_gram708_run32_eq (box17503_10_gram708_run40_eq)))))

def box17503_10_gram708 : Tree 11 := .close 44 0xa852a271826172618690218061a982a5a28582436052a6718671657142a0321050984296619475a192a19031403121a064a961a95198a09895a393814381a371a94175a853a891a8a398718387a184a19381a08190818031
private theorem box17503_10_gram708_checked : box17503_10_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram704_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram708_run (by decide +kernel)

def box17503_10_gram704 : Tree 11 := .split 5 0x90a1a941903191a8a081 1 8 (126034387028458) box17503_10_gram705 box17503_10_gram708
private theorem box17503_10_gram704_checked : box17503_10_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram703_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram704_run box17503_10_gram704_left_eq box17503_10_gram704_right_eq box17503_10_gram705_checked box17503_10_gram708_checked

private def box17503_10_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram703_right.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_10_gram709_run0 : Option (Grid 11) := box17503_10_gram709_run0Rows.map Grid.ofRows
private theorem box17503_10_gram709_run0_eq : (box17503_10_gram703_right.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_10_gram709_run0 := by decide +kernel

private theorem box17503_10_gram709_run : box17503_10_gram703_right.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_10_gram709_run0 :=
  box17503_10_gram709_run0_eq

private def box17503_10_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram709_run0 0 0 1 8 (126034387028458) false).map Grid.toRows)
private def box17503_10_gram709_left : Option (Grid 11) := box17503_10_gram709_leftRows.map Grid.ofRows
private theorem box17503_10_gram709_left_eq : splitChild? row17503Orientation.signs box17503_10_gram709_run0 0 0 1 8 (126034387028458) false = box17503_10_gram709_left := by decide +kernel

private def box17503_10_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram709_run0 0 0 1 8 (126034387028458) true).map Grid.toRows)
private def box17503_10_gram709_right : Option (Grid 11) := box17503_10_gram709_rightRows.map Grid.ofRows
private theorem box17503_10_gram709_right_eq : splitChild? row17503Orientation.signs box17503_10_gram709_run0 0 0 1 8 (126034387028458) true = box17503_10_gram709_right := by decide +kernel

private def box17503_10_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram709_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031))).map Grid.toRows)
private def box17503_10_gram710_run0 : Option (Grid 11) := box17503_10_gram710_run0Rows.map Grid.ofRows
private theorem box17503_10_gram710_run0_eq : (box17503_10_gram709_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031)) = box17503_10_gram710_run0 := by decide +kernel

private theorem box17503_10_gram710_run : box17503_10_gram709_left.bind (run row17503Orientation.signs 5 0xa0419041a08140818031) = box17503_10_gram710_run0 :=
  box17503_10_gram710_run0_eq

private def box17503_10_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram710_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram710_left : Option (Grid 11) := box17503_10_gram710_leftRows.map Grid.ofRows
private theorem box17503_10_gram710_left_eq : splitChild? row17503Orientation.signs box17503_10_gram710_run0 0 0 1 10 (111268983051703) false = box17503_10_gram710_left := by decide +kernel

private def box17503_10_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram710_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram710_right : Option (Grid 11) := box17503_10_gram710_rightRows.map Grid.ofRows
private theorem box17503_10_gram710_right_eq : splitChild? row17503Orientation.signs box17503_10_gram710_run0 0 0 1 10 (111268983051703) true = box17503_10_gram710_right := by decide +kernel

private def box17503_10_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram710_left.bind (run row17503Orientation.signs 8 0x97a1a980908190a1a98090a1918484a1a981a041))).map Grid.toRows)
private def box17503_10_gram711_run0 : Option (Grid 11) := box17503_10_gram711_run0Rows.map Grid.ofRows
private theorem box17503_10_gram711_run0_eq : (box17503_10_gram710_left.bind (run row17503Orientation.signs 8 0x97a1a980908190a1a98090a1918484a1a981a041)) = box17503_10_gram711_run0 := by decide +kernel

private def box17503_10_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram711_run0.bind (run row17503Orientation.signs 2 0x97a1a980))).map Grid.toRows)
private def box17503_10_gram711_run8 : Option (Grid 11) := box17503_10_gram711_run8Rows.map Grid.ofRows
private theorem box17503_10_gram711_run8_eq : (box17503_10_gram711_run0.bind (run row17503Orientation.signs 2 0x97a1a980)) = box17503_10_gram711_run8 := by decide +kernel

private theorem box17503_10_gram711_run : box17503_10_gram710_left.bind (run row17503Orientation.signs 10 0x97a1a980908190a1a98090a1918484a1a981a041) = box17503_10_gram711_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x97a1a980908190a1a98090a1918484a1a981a041 box17503_10_gram711_run0_eq (box17503_10_gram711_run8_eq)

private def box17503_10_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram711_run8 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram711_left : Option (Grid 11) := box17503_10_gram711_leftRows.map Grid.ofRows
private theorem box17503_10_gram711_left_eq : splitChild? row17503Orientation.signs box17503_10_gram711_run8 0 0 8 10 (-161370278254331) false = box17503_10_gram711_left := by decide +kernel

private def box17503_10_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram711_run8 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram711_right : Option (Grid 11) := box17503_10_gram711_rightRows.map Grid.ofRows
private theorem box17503_10_gram711_right_eq : splitChild? row17503Orientation.signs box17503_10_gram711_run8 0 0 8 10 (-161370278254331) true = box17503_10_gram711_right := by decide +kernel

private def box17503_10_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram711_left.bind (run row17503Orientation.signs 8 0x74a17481a98064a953a891a884a1a381a081a980))).map Grid.toRows)
private def box17503_10_gram712_run0 : Option (Grid 11) := box17503_10_gram712_run0Rows.map Grid.ofRows
private theorem box17503_10_gram712_run0_eq : (box17503_10_gram711_left.bind (run row17503Orientation.signs 8 0x74a17481a98064a953a891a884a1a381a081a980)) = box17503_10_gram712_run0 := by decide +kernel

private def box17503_10_gram712_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram712_run0.bind (run row17503Orientation.signs 2 0x74a17481))).map Grid.toRows)
private def box17503_10_gram712_run8 : Option (Grid 11) := box17503_10_gram712_run8Rows.map Grid.ofRows
private theorem box17503_10_gram712_run8_eq : (box17503_10_gram712_run0.bind (run row17503Orientation.signs 2 0x74a17481)) = box17503_10_gram712_run8 := by decide +kernel

private theorem box17503_10_gram712_run : box17503_10_gram711_left.bind (run row17503Orientation.signs 10 0x74a17481a98064a953a891a884a1a381a081a980) = box17503_10_gram712_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x74a17481a98064a953a891a884a1a381a081a980 box17503_10_gram712_run0_eq (box17503_10_gram712_run8_eq)

private def box17503_10_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram712_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram712_left : Option (Grid 11) := box17503_10_gram712_leftRows.map Grid.ofRows
private theorem box17503_10_gram712_left_eq : splitChild? row17503Orientation.signs box17503_10_gram712_run8 0 0 1 8 (113882409923818) false = box17503_10_gram712_left := by decide +kernel

private def box17503_10_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram712_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram712_right : Option (Grid 11) := box17503_10_gram712_rightRows.map Grid.ofRows
private theorem box17503_10_gram712_right_eq : splitChild? row17503Orientation.signs box17503_10_gram712_run8 0 0 1 8 (113882409923818) true = box17503_10_gram712_right := by decide +kernel

private def box17503_10_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram712_left.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a87296518384a192a1a081908180312180))).map Grid.toRows)
private def box17503_10_gram713_run0 : Option (Grid 11) := box17503_10_gram713_run0Rows.map Grid.ofRows
private theorem box17503_10_gram713_run0_eq : (box17503_10_gram712_left.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a87296518384a192a1a081908180312180)) = box17503_10_gram713_run0 := by decide +kernel

private def box17503_10_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram713_run0.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a8))).map Grid.toRows)
private def box17503_10_gram713_run8 : Option (Grid 11) := box17503_10_gram713_run8Rows.map Grid.ofRows
private theorem box17503_10_gram713_run8_eq : (box17503_10_gram713_run0.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a8)) = box17503_10_gram713_run8 := by decide +kernel

private def box17503_10_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram713_run8.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a251))).map Grid.toRows)
private def box17503_10_gram713_run16 : Option (Grid 11) := box17503_10_gram713_run16Rows.map Grid.ofRows
private theorem box17503_10_gram713_run16_eq : (box17503_10_gram713_run8.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a251)) = box17503_10_gram713_run16 := by decide +kernel

private def box17503_10_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram713_run16.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a285))).map Grid.toRows)
private def box17503_10_gram713_run24 : Option (Grid 11) := box17503_10_gram713_run24Rows.map Grid.ofRows
private theorem box17503_10_gram713_run24_eq : (box17503_10_gram713_run16.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a285)) = box17503_10_gram713_run24 := by decide +kernel

private def box17503_10_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram713_run24.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a0849064806380))).map Grid.toRows)
private def box17503_10_gram713_run32 : Option (Grid 11) := box17503_10_gram713_run32Rows.map Grid.ofRows
private theorem box17503_10_gram713_run32_eq : (box17503_10_gram713_run24.bind (run row17503Orientation.signs 8 0x42636492648263726342643292a172a14381328182a0849064806380)) = box17503_10_gram713_run32 := by decide +kernel

private def box17503_10_gram713_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram713_run32.bind (run row17503Orientation.signs 6 0x426364926482637263426432))).map Grid.toRows)
private def box17503_10_gram713_run40 : Option (Grid 11) := box17503_10_gram713_run40Rows.map Grid.ofRows
private theorem box17503_10_gram713_run40_eq : (box17503_10_gram713_run32.bind (run row17503Orientation.signs 6 0x426364926482637263426432)) = box17503_10_gram713_run40 := by decide +kernel

private theorem box17503_10_gram713_run : box17503_10_gram712_left.bind (run row17503Orientation.signs 46 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a87296518384a192a1a081908180312180) = box17503_10_gram713_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a87296518384a192a1a081908180312180 box17503_10_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a8 box17503_10_gram713_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a251 box17503_10_gram713_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a285 box17503_10_gram713_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x42636492648263726342643292a172a14381328182a0849064806380 box17503_10_gram713_run32_eq (box17503_10_gram713_run40_eq)))))

def box17503_10_gram713 : Tree 11 := .close 46 0x42636492648263726342643292a172a14381328182a08490648063804280218032107296427682a572a5a28590a286929052605275a192a14081a25182a0a98095802180421075a851a850a87296518384a192a1a081908180312180
private theorem box17503_10_gram713_checked : box17503_10_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram712_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram713_run (by decide +kernel)

private def box17503_10_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram712_right.bind (run row17503Orientation.signs 8 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a850a89184718387a184a1a08190818031))).map Grid.toRows)
private def box17503_10_gram714_run0 : Option (Grid 11) := box17503_10_gram714_run0Rows.map Grid.ofRows
private theorem box17503_10_gram714_run0_eq : (box17503_10_gram712_right.bind (run row17503Orientation.signs 8 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a850a89184718387a184a1a08190818031)) = box17503_10_gram714_run0 := by decide +kernel

private def box17503_10_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram714_run0.bind (run row17503Orientation.signs 8 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a8))).map Grid.toRows)
private def box17503_10_gram714_run8 : Option (Grid 11) := box17503_10_gram714_run8Rows.map Grid.ofRows
private theorem box17503_10_gram714_run8_eq : (box17503_10_gram714_run0.bind (run row17503Orientation.signs 8 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a8)) = box17503_10_gram714_run8 := by decide +kernel

private def box17503_10_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram714_run8.bind (run row17503Orientation.signs 8 0xa175718351a2517275a1a27187217521218051a8729682a5a285))).map Grid.toRows)
private def box17503_10_gram714_run16 : Option (Grid 11) := box17503_10_gram714_run16Rows.map Grid.ofRows
private theorem box17503_10_gram714_run16_eq : (box17503_10_gram714_run8.bind (run row17503Orientation.signs 8 0xa175718351a2517275a1a27187217521218051a8729682a5a285)) = box17503_10_gram714_run16 := by decide +kernel

private def box17503_10_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram714_run16.bind (run row17503Orientation.signs 5 0xa175718351a2517275a1))).map Grid.toRows)
private def box17503_10_gram714_run24 : Option (Grid 11) := box17503_10_gram714_run24Rows.map Grid.ofRows
private theorem box17503_10_gram714_run24_eq : (box17503_10_gram714_run16.bind (run row17503Orientation.signs 5 0xa175718351a2517275a1)) = box17503_10_gram714_run24 := by decide +kernel

private theorem box17503_10_gram714_run : box17503_10_gram712_right.bind (run row17503Orientation.signs 29 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a850a89184718387a184a1a08190818031) = box17503_10_gram714_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a850a89184718387a184a1a08190818031 box17503_10_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a8 box17503_10_gram714_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa175718351a2517275a1a27187217521218051a8729682a5a285 box17503_10_gram714_run16_eq (box17503_10_gram714_run24_eq)))

def box17503_10_gram714 : Tree 11 := .close 29 0xa175718351a2517275a1a27187217521218051a8729682a5a28597a192a1a25182a0a9802180512051a850a89184718387a184a1a08190818031
private theorem box17503_10_gram714_checked : box17503_10_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram712_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram714_run (by decide +kernel)

def box17503_10_gram712 : Tree 11 := .split 10 0x74a17481a98064a953a891a884a1a381a081a980 1 8 (113882409923818) box17503_10_gram713 box17503_10_gram714
private theorem box17503_10_gram712_checked : box17503_10_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram711_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram712_run box17503_10_gram712_left_eq box17503_10_gram712_right_eq box17503_10_gram713_checked box17503_10_gram714_checked

private def box17503_10_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram711_right.bind (run row17503Orientation.signs 8 0x54a151a85183605253a850a8a381a081))).map Grid.toRows)
private def box17503_10_gram715_run0 : Option (Grid 11) := box17503_10_gram715_run0Rows.map Grid.ofRows
private theorem box17503_10_gram715_run0_eq : (box17503_10_gram711_right.bind (run row17503Orientation.signs 8 0x54a151a85183605253a850a8a381a081)) = box17503_10_gram715_run0 := by decide +kernel

private theorem box17503_10_gram715_run : box17503_10_gram711_right.bind (run row17503Orientation.signs 8 0x54a151a85183605253a850a8a381a081) = box17503_10_gram715_run0 :=
  box17503_10_gram715_run0_eq

private def box17503_10_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram715_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram715_left : Option (Grid 11) := box17503_10_gram715_leftRows.map Grid.ofRows
private theorem box17503_10_gram715_left_eq : splitChild? row17503Orientation.signs box17503_10_gram715_run0 0 0 1 8 (113882409923818) false = box17503_10_gram715_left := by decide +kernel

private def box17503_10_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram715_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram715_right : Option (Grid 11) := box17503_10_gram715_rightRows.map Grid.ofRows
private theorem box17503_10_gram715_right_eq : splitChild? row17503Orientation.signs box17503_10_gram715_run0 0 0 1 8 (113882409923818) true = box17503_10_gram715_right := by decide +kernel

private def box17503_10_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram715_left.bind (run row17503Orientation.signs 8 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a192a182a1a0814081a251425180312180))).map Grid.toRows)
private def box17503_10_gram716_run0 : Option (Grid 11) := box17503_10_gram716_run0Rows.map Grid.ofRows
private theorem box17503_10_gram716_run0_eq : (box17503_10_gram715_left.bind (run row17503Orientation.signs 8 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a192a182a1a0814081a251425180312180)) = box17503_10_gram716_run0 := by decide +kernel

private def box17503_10_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram716_run0.bind (run row17503Orientation.signs 8 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a1))).map Grid.toRows)
private def box17503_10_gram716_run8 : Option (Grid 11) := box17503_10_gram716_run8Rows.map Grid.ofRows
private theorem box17503_10_gram716_run8_eq : (box17503_10_gram716_run0.bind (run row17503Orientation.signs 8 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a1)) = box17503_10_gram716_run8 := by decide +kernel

private def box17503_10_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram716_run8.bind (run row17503Orientation.signs 8 0xa164a69264926482617292a172a142a184a082a021a06480))).map Grid.toRows)
private def box17503_10_gram716_run16 : Option (Grid 11) := box17503_10_gram716_run16Rows.map Grid.ofRows
private theorem box17503_10_gram716_run16_eq : (box17503_10_gram716_run8.bind (run row17503Orientation.signs 8 0xa164a69264926482617292a172a142a184a082a021a06480)) = box17503_10_gram716_run16 := by decide +kernel

private def box17503_10_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram716_run16.bind (run row17503Orientation.signs 4 0xa164a69264926482))).map Grid.toRows)
private def box17503_10_gram716_run24 : Option (Grid 11) := box17503_10_gram716_run24Rows.map Grid.ofRows
private theorem box17503_10_gram716_run24_eq : (box17503_10_gram716_run16.bind (run row17503Orientation.signs 4 0xa164a69264926482)) = box17503_10_gram716_run24 := by decide +kernel

private theorem box17503_10_gram716_run : box17503_10_gram715_left.bind (run row17503Orientation.signs 28 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a192a182a1a0814081a251425180312180) = box17503_10_gram716_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a192a182a1a0814081a251425180312180 box17503_10_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a1 box17503_10_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa164a69264926482617292a172a142a184a082a021a06480 box17503_10_gram716_run16_eq (box17503_10_gram716_run24_eq)))

def box17503_10_gram716 : Tree 11 := .close 28 0xa164a69264926482617292a172a142a184a082a021a06480a2806120729682a5a2859184a08284a192a182a1a0814081a251425180312180
private theorem box17503_10_gram716_checked : box17503_10_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram715_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram716_run (by decide +kernel)

private def box17503_10_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram715_right.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a06480218051a850a884a140a1a0818031))).map Grid.toRows)
private def box17503_10_gram717_run0 : Option (Grid 11) := box17503_10_gram717_run0Rows.map Grid.ofRows
private theorem box17503_10_gram717_run0_eq : (box17503_10_gram715_right.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a06480218051a850a884a140a1a0818031)) = box17503_10_gram717_run0 := by decide +kernel

private def box17503_10_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram717_run0.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a0))).map Grid.toRows)
private def box17503_10_gram717_run8 : Option (Grid 11) := box17503_10_gram717_run8Rows.map Grid.ofRows
private theorem box17503_10_gram717_run8_eq : (box17503_10_gram717_run0.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a0)) = box17503_10_gram717_run8 := by decide +kernel

private def box17503_10_gram717_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram717_run8.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2))).map Grid.toRows)
private def box17503_10_gram717_run16 : Option (Grid 11) := box17503_10_gram717_run16Rows.map Grid.ofRows
private theorem box17503_10_gram717_run16_eq : (box17503_10_gram717_run8.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2)) = box17503_10_gram717_run16 := by decide +kernel

private def box17503_10_gram717_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram717_run16.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240))).map Grid.toRows)
private def box17503_10_gram717_run24 : Option (Grid 11) := box17503_10_gram717_run24Rows.map Grid.ofRows
private theorem box17503_10_gram717_run24_eq : (box17503_10_gram717_run16.bind (run row17503Orientation.signs 8 0x4263648263726342643272a13281726164806380428021808240)) = box17503_10_gram717_run24 := by decide +kernel

private def box17503_10_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram717_run24.bind (run row17503Orientation.signs 5 0x42636482637263426432))).map Grid.toRows)
private def box17503_10_gram717_run32 : Option (Grid 11) := box17503_10_gram717_run32Rows.map Grid.ofRows
private theorem box17503_10_gram717_run32_eq : (box17503_10_gram717_run24.bind (run row17503Orientation.signs 5 0x42636482637263426432)) = box17503_10_gram717_run32 := by decide +kernel

private theorem box17503_10_gram717_run : box17503_10_gram715_right.bind (run row17503Orientation.signs 37 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a06480218051a850a884a140a1a0818031) = box17503_10_gram717_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a06480218051a850a884a140a1a0818031 box17503_10_gram717_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a0 box17503_10_gram717_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2 box17503_10_gram717_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4263648263726342643272a13281726164806380428021808240 box17503_10_gram717_run24_eq (box17503_10_gram717_run32_eq))))

def box17503_10_gram717 : Tree 11 := .close 37 0x4263648263726342643272a13281726164806380428021808240324061207296429682a5a285619491a2605292a142a143814081a251425182a06480218051a850a884a140a1a0818031
private theorem box17503_10_gram717_checked : box17503_10_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram715_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram717_run (by decide +kernel)

def box17503_10_gram715 : Tree 11 := .split 8 0x54a151a85183605253a850a8a381a081 1 8 (113882409923818) box17503_10_gram716 box17503_10_gram717
private theorem box17503_10_gram715_checked : box17503_10_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram711_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram715_run box17503_10_gram715_left_eq box17503_10_gram715_right_eq box17503_10_gram716_checked box17503_10_gram717_checked

def box17503_10_gram711 : Tree 11 := .split 10 0x97a1a980908190a1a98090a1918484a1a981a041 8 10 (-161370278254331) box17503_10_gram712 box17503_10_gram715
private theorem box17503_10_gram711_checked : box17503_10_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram710_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram711_run box17503_10_gram711_left_eq box17503_10_gram711_right_eq box17503_10_gram712_checked box17503_10_gram715_checked

private def box17503_10_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram710_right.bind (run row17503Orientation.signs 8 0x4381908191a4918484a190a1a981a081))).map Grid.toRows)
private def box17503_10_gram718_run0 : Option (Grid 11) := box17503_10_gram718_run0Rows.map Grid.ofRows
private theorem box17503_10_gram718_run0_eq : (box17503_10_gram710_right.bind (run row17503Orientation.signs 8 0x4381908191a4918484a190a1a981a081)) = box17503_10_gram718_run0 := by decide +kernel

private theorem box17503_10_gram718_run : box17503_10_gram710_right.bind (run row17503Orientation.signs 8 0x4381908191a4918484a190a1a981a081) = box17503_10_gram718_run0 :=
  box17503_10_gram718_run0_eq

private def box17503_10_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram718_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram718_left : Option (Grid 11) := box17503_10_gram718_leftRows.map Grid.ofRows
private theorem box17503_10_gram718_left_eq : splitChild? row17503Orientation.signs box17503_10_gram718_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram718_left := by decide +kernel

private def box17503_10_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram718_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram718_right : Option (Grid 11) := box17503_10_gram718_rightRows.map Grid.ofRows
private theorem box17503_10_gram718_right_eq : splitChild? row17503Orientation.signs box17503_10_gram718_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram718_right := by decide +kernel

private def box17503_10_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram718_left.bind (run row17503Orientation.signs 8 0xa385619464a997a1a98095a853a891a890a87483718387a1a081))).map Grid.toRows)
private def box17503_10_gram719_run0 : Option (Grid 11) := box17503_10_gram719_run0Rows.map Grid.ofRows
private theorem box17503_10_gram719_run0_eq : (box17503_10_gram718_left.bind (run row17503Orientation.signs 8 0xa385619464a997a1a98095a853a891a890a87483718387a1a081)) = box17503_10_gram719_run0 := by decide +kernel

private def box17503_10_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram719_run0.bind (run row17503Orientation.signs 5 0xa385619464a997a1a980))).map Grid.toRows)
private def box17503_10_gram719_run8 : Option (Grid 11) := box17503_10_gram719_run8Rows.map Grid.ofRows
private theorem box17503_10_gram719_run8_eq : (box17503_10_gram719_run0.bind (run row17503Orientation.signs 5 0xa385619464a997a1a980)) = box17503_10_gram719_run8 := by decide +kernel

private theorem box17503_10_gram719_run : box17503_10_gram718_left.bind (run row17503Orientation.signs 13 0xa385619464a997a1a98095a853a891a890a87483718387a1a081) = box17503_10_gram719_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa385619464a997a1a98095a853a891a890a87483718387a1a081 box17503_10_gram719_run0_eq (box17503_10_gram719_run8_eq)

private def box17503_10_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram719_run8 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram719_left : Option (Grid 11) := box17503_10_gram719_leftRows.map Grid.ofRows
private theorem box17503_10_gram719_left_eq : splitChild? row17503Orientation.signs box17503_10_gram719_run8 0 0 1 8 (113882409923818) false = box17503_10_gram719_left := by decide +kernel

private def box17503_10_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram719_run8 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram719_right : Option (Grid 11) := box17503_10_gram719_rightRows.map Grid.ofRows
private theorem box17503_10_gram719_right_eq : splitChild? row17503Orientation.signs box17503_10_gram719_run8 0 0 1 8 (113882409923818) true = box17503_10_gram719_right := by decide +kernel

private def box17503_10_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram719_left.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a384a192a1a3819381408180312180))).map Grid.toRows)
private def box17503_10_gram720_run0 : Option (Grid 11) := box17503_10_gram720_run0Rows.map Grid.ofRows
private theorem box17503_10_gram720_run0_eq : (box17503_10_gram719_left.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a384a192a1a3819381408180312180)) = box17503_10_gram720_run0 := by decide +kernel

private def box17503_10_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram720_run0.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a8519872964296))).map Grid.toRows)
private def box17503_10_gram720_run8 : Option (Grid 11) := box17503_10_gram720_run8Rows.map Grid.ofRows
private theorem box17503_10_gram720_run8_eq : (box17503_10_gram720_run0.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a271726175214280218082406120421075a851a8519872964296)) = box17503_10_gram720_run8 := by decide +kernel

private def box17503_10_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram720_run8.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a2717261752142802180))).map Grid.toRows)
private def box17503_10_gram720_run16 : Option (Grid 11) := box17503_10_gram720_run16Rows.map Grid.ofRows
private theorem box17503_10_gram720_run16_eq : (box17503_10_gram720_run8.bind (run row17503Orientation.signs 8 0x427672a5a28575a174a1a2717261752142802180)) = box17503_10_gram720_run16 := by decide +kernel

private def box17503_10_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram720_run16.bind (run row17503Orientation.signs 2 0x427672a5))).map Grid.toRows)
private def box17503_10_gram720_run24 : Option (Grid 11) := box17503_10_gram720_run24Rows.map Grid.ofRows
private theorem box17503_10_gram720_run24_eq : (box17503_10_gram720_run16.bind (run row17503Orientation.signs 2 0x427672a5)) = box17503_10_gram720_run24 := by decide +kernel

private theorem box17503_10_gram720_run : box17503_10_gram719_left.bind (run row17503Orientation.signs 26 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a384a192a1a3819381408180312180) = box17503_10_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a384a192a1a3819381408180312180 box17503_10_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x427672a5a28575a174a1a271726175214280218082406120421075a851a8519872964296 box17503_10_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x427672a5a28575a174a1a2717261752142802180 box17503_10_gram720_run16_eq (box17503_10_gram720_run24_eq)))

def box17503_10_gram720 : Tree 11 := .close 26 0x427672a5a28575a174a1a271726175214280218082406120421075a851a851987296429695a384a192a1a3819381408180312180
private theorem box17503_10_gram720_checked : box17503_10_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram719_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram720_run (by decide +kernel)

private def box17503_10_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram719_right.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a8519895a3718387a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram721_run0 : Option (Grid 11) := box17503_10_gram721_run0Rows.map Grid.ofRows
private theorem box17503_10_gram721_run0_eq : (box17503_10_gram719_right.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a8519895a3718387a140a1a3819381a0818031)) = box17503_10_gram721_run0 := by decide +kernel

private def box17503_10_gram721_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram721_run0.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a85198))).map Grid.toRows)
private def box17503_10_gram721_run8 : Option (Grid 11) := box17503_10_gram721_run8Rows.map Grid.ofRows
private theorem box17503_10_gram721_run8_eq : (box17503_10_gram721_run0.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a85198)) = box17503_10_gram721_run8 := by decide +kernel

private def box17503_10_gram721_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram721_run8.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a142a197814081a251))).map Grid.toRows)
private def box17503_10_gram721_run16 : Option (Grid 11) := box17503_10_gram721_run16Rows.map Grid.ofRows
private theorem box17503_10_gram721_run16_eq : (box17503_10_gram721_run8.bind (run row17503Orientation.signs 8 0x80212180824021a9a29772964296927682a597a192a142a197814081a251)) = box17503_10_gram721_run16 := by decide +kernel

private def box17503_10_gram721_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram721_run16.bind (run row17503Orientation.signs 7 0x80212180824021a9a29772964296))).map Grid.toRows)
private def box17503_10_gram721_run24 : Option (Grid 11) := box17503_10_gram721_run24Rows.map Grid.ofRows
private theorem box17503_10_gram721_run24_eq : (box17503_10_gram721_run16.bind (run row17503Orientation.signs 7 0x80212180824021a9a29772964296)) = box17503_10_gram721_run24 := by decide +kernel

private theorem box17503_10_gram721_run : box17503_10_gram719_right.bind (run row17503Orientation.signs 31 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a8519895a3718387a140a1a3819381a0818031) = box17503_10_gram721_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a8519895a3718387a140a1a3819381a0818031 box17503_10_gram721_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a85198 box17503_10_gram721_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x80212180824021a9a29772964296927682a597a192a142a197814081a251 box17503_10_gram721_run16_eq (box17503_10_gram721_run24_eq)))

def box17503_10_gram721 : Tree 11 := .close 31 0x80212180824021a9a29772964296927682a597a192a142a197814081a2517251a94142a0218075a891a851a8519895a3718387a140a1a3819381a0818031
private theorem box17503_10_gram721_checked : box17503_10_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram719_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram721_run (by decide +kernel)

def box17503_10_gram719 : Tree 11 := .split 13 0xa385619464a997a1a98095a853a891a890a87483718387a1a081 1 8 (113882409923818) box17503_10_gram720 box17503_10_gram721
private theorem box17503_10_gram719_checked : box17503_10_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram718_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram719_run box17503_10_gram719_left_eq box17503_10_gram719_right_eq box17503_10_gram720_checked box17503_10_gram721_checked

private def box17503_10_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram718_right.bind (run row17503Orientation.signs 4 0x53a895a891a8a381))).map Grid.toRows)
private def box17503_10_gram722_run0 : Option (Grid 11) := box17503_10_gram722_run0Rows.map Grid.ofRows
private theorem box17503_10_gram722_run0_eq : (box17503_10_gram718_right.bind (run row17503Orientation.signs 4 0x53a895a891a8a381)) = box17503_10_gram722_run0 := by decide +kernel

private theorem box17503_10_gram722_run : box17503_10_gram718_right.bind (run row17503Orientation.signs 4 0x53a895a891a8a381) = box17503_10_gram722_run0 :=
  box17503_10_gram722_run0_eq

private def box17503_10_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram722_run0 0 0 1 8 (113882409923818) false).map Grid.toRows)
private def box17503_10_gram722_left : Option (Grid 11) := box17503_10_gram722_leftRows.map Grid.ofRows
private theorem box17503_10_gram722_left_eq : splitChild? row17503Orientation.signs box17503_10_gram722_run0 0 0 1 8 (113882409923818) false = box17503_10_gram722_left := by decide +kernel

private def box17503_10_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram722_run0 0 0 1 8 (113882409923818) true).map Grid.toRows)
private def box17503_10_gram722_right : Option (Grid 11) := box17503_10_gram722_rightRows.map Grid.ofRows
private theorem box17503_10_gram722_right_eq : splitChild? row17503Orientation.signs box17503_10_gram722_run0 0 0 1 8 (113882409923818) true = box17503_10_gram722_right := by decide +kernel

private def box17503_10_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram722_left.bind (run row17503Orientation.signs 8 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580218051a850a85183a081908140818031))).map Grid.toRows)
private def box17503_10_gram723_run0 : Option (Grid 11) := box17503_10_gram723_run0Rows.map Grid.ofRows
private theorem box17503_10_gram723_run0_eq : (box17503_10_gram722_left.bind (run row17503Orientation.signs 8 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580218051a850a85183a081908140818031)) = box17503_10_gram723_run0 := by decide +kernel

private def box17503_10_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram723_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580))).map Grid.toRows)
private def box17503_10_gram723_run8 : Option (Grid 11) := box17503_10_gram723_run8Rows.map Grid.ofRows
private theorem box17503_10_gram723_run8_eq : (box17503_10_gram723_run0.bind (run row17503Orientation.signs 8 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580)) = box17503_10_gram723_run8 := by decide +kernel

private def box17503_10_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram723_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a182a0218082a5))).map Grid.toRows)
private def box17503_10_gram723_run16 : Option (Grid 11) := box17503_10_gram723_run16Rows.map Grid.ofRows
private theorem box17503_10_gram723_run16_eq : (box17503_10_gram723_run8.bind (run row17503Orientation.signs 8 0x806486926082605292a182a0218082a5)) = box17503_10_gram723_run16 := by decide +kernel

private theorem box17503_10_gram723_run : box17503_10_gram722_left.bind (run row17503Orientation.signs 24 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580218051a850a85183a081908140818031) = box17503_10_gram723_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580218051a850a85183a081908140818031 box17503_10_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580 box17503_10_gram723_run8_eq (box17503_10_gram723_run16_eq))

def box17503_10_gram723 : Tree 11 := .close 24 0x806486926082605292a182a0218082a5a2858692659292a1a25182a0a9809580218051a850a85183a081908140818031
private theorem box17503_10_gram723_checked : box17503_10_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram722_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram723_run (by decide +kernel)

private def box17503_10_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram722_right.bind (run row17503Orientation.signs 8 0x427672a164804280729682a5a285605297a174a192a182a042a0a980218050a8718387a17481a08140818031))).map Grid.toRows)
private def box17503_10_gram724_run0 : Option (Grid 11) := box17503_10_gram724_run0Rows.map Grid.ofRows
private theorem box17503_10_gram724_run0_eq : (box17503_10_gram722_right.bind (run row17503Orientation.signs 8 0x427672a164804280729682a5a285605297a174a192a182a042a0a980218050a8718387a17481a08140818031)) = box17503_10_gram724_run0 := by decide +kernel

private def box17503_10_gram724_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram724_run0.bind (run row17503Orientation.signs 8 0x427672a164804280729682a5a285605297a174a192a182a042a0a980))).map Grid.toRows)
private def box17503_10_gram724_run8 : Option (Grid 11) := box17503_10_gram724_run8Rows.map Grid.ofRows
private theorem box17503_10_gram724_run8_eq : (box17503_10_gram724_run0.bind (run row17503Orientation.signs 8 0x427672a164804280729682a5a285605297a174a192a182a042a0a980)) = box17503_10_gram724_run8 := by decide +kernel

private def box17503_10_gram724_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram724_run8.bind (run row17503Orientation.signs 6 0x427672a164804280729682a5))).map Grid.toRows)
private def box17503_10_gram724_run16 : Option (Grid 11) := box17503_10_gram724_run16Rows.map Grid.ofRows
private theorem box17503_10_gram724_run16_eq : (box17503_10_gram724_run8.bind (run row17503Orientation.signs 6 0x427672a164804280729682a5)) = box17503_10_gram724_run16 := by decide +kernel

private theorem box17503_10_gram724_run : box17503_10_gram722_right.bind (run row17503Orientation.signs 22 0x427672a164804280729682a5a285605297a174a192a182a042a0a980218050a8718387a17481a08140818031) = box17503_10_gram724_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x427672a164804280729682a5a285605297a174a192a182a042a0a980218050a8718387a17481a08140818031 box17503_10_gram724_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x427672a164804280729682a5a285605297a174a192a182a042a0a980 box17503_10_gram724_run8_eq (box17503_10_gram724_run16_eq))

def box17503_10_gram724 : Tree 11 := .close 22 0x427672a164804280729682a5a285605297a174a192a182a042a0a980218050a8718387a17481a08140818031
private theorem box17503_10_gram724_checked : box17503_10_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram722_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram724_run (by decide +kernel)

def box17503_10_gram722 : Tree 11 := .split 4 0x53a895a891a8a381 1 8 (113882409923818) box17503_10_gram723 box17503_10_gram724
private theorem box17503_10_gram722_checked : box17503_10_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram718_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram722_run box17503_10_gram722_left_eq box17503_10_gram722_right_eq box17503_10_gram723_checked box17503_10_gram724_checked

def box17503_10_gram718 : Tree 11 := .split 8 0x4381908191a4918484a190a1a981a081 8 10 (-161370278254331) box17503_10_gram719 box17503_10_gram722
private theorem box17503_10_gram718_checked : box17503_10_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram710_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram718_run box17503_10_gram718_left_eq box17503_10_gram718_right_eq box17503_10_gram719_checked box17503_10_gram722_checked

def box17503_10_gram710 : Tree 11 := .split 5 0xa0419041a08140818031 1 10 (111268983051703) box17503_10_gram711 box17503_10_gram718
private theorem box17503_10_gram710_checked : box17503_10_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram709_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram710_run box17503_10_gram710_left_eq box17503_10_gram710_right_eq box17503_10_gram711_checked box17503_10_gram718_checked

private def box17503_10_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram709_right.bind (run row17503Orientation.signs 8 0x91a87483908387a184a193814381a0818031))).map Grid.toRows)
private def box17503_10_gram725_run0 : Option (Grid 11) := box17503_10_gram725_run0Rows.map Grid.ofRows
private theorem box17503_10_gram725_run0_eq : (box17503_10_gram709_right.bind (run row17503Orientation.signs 8 0x91a87483908387a184a193814381a0818031)) = box17503_10_gram725_run0 := by decide +kernel

private def box17503_10_gram725_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram725_run0.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_10_gram725_run8 : Option (Grid 11) := box17503_10_gram725_run8Rows.map Grid.ofRows
private theorem box17503_10_gram725_run8_eq : (box17503_10_gram725_run0.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_10_gram725_run8 := by decide +kernel

private theorem box17503_10_gram725_run : box17503_10_gram709_right.bind (run row17503Orientation.signs 9 0x91a87483908387a184a193814381a0818031) = box17503_10_gram725_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a87483908387a184a193814381a0818031 box17503_10_gram725_run0_eq (box17503_10_gram725_run8_eq)

private def box17503_10_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram725_run8 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram725_left : Option (Grid 11) := box17503_10_gram725_leftRows.map Grid.ofRows
private theorem box17503_10_gram725_left_eq : splitChild? row17503Orientation.signs box17503_10_gram725_run8 0 0 1 10 (111268983051703) false = box17503_10_gram725_left := by decide +kernel

private def box17503_10_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram725_run8 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram725_right : Option (Grid 11) := box17503_10_gram725_rightRows.map Grid.ofRows
private theorem box17503_10_gram725_right_eq : splitChild? row17503Orientation.signs box17503_10_gram725_run8 0 0 1 10 (111268983051703) true = box17503_10_gram725_right := by decide +kernel

private def box17503_10_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram725_left.bind (run row17503Orientation.signs 7 0x53a840314381908190a1a371a941))).map Grid.toRows)
private def box17503_10_gram726_run0 : Option (Grid 11) := box17503_10_gram726_run0Rows.map Grid.ofRows
private theorem box17503_10_gram726_run0_eq : (box17503_10_gram725_left.bind (run row17503Orientation.signs 7 0x53a840314381908190a1a371a941)) = box17503_10_gram726_run0 := by decide +kernel

private theorem box17503_10_gram726_run : box17503_10_gram725_left.bind (run row17503Orientation.signs 7 0x53a840314381908190a1a371a941) = box17503_10_gram726_run0 :=
  box17503_10_gram726_run0_eq

private def box17503_10_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram726_run0 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram726_left : Option (Grid 11) := box17503_10_gram726_leftRows.map Grid.ofRows
private theorem box17503_10_gram726_left_eq : splitChild? row17503Orientation.signs box17503_10_gram726_run0 0 0 8 10 (-161370278254331) false = box17503_10_gram726_left := by decide +kernel

private def box17503_10_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram726_run0 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram726_right : Option (Grid 11) := box17503_10_gram726_rightRows.map Grid.ofRows
private theorem box17503_10_gram726_right_eq : splitChild? row17503Orientation.signs box17503_10_gram726_run0 0 0 8 10 (-161370278254331) true = box17503_10_gram726_right := by decide +kernel

private def box17503_10_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram726_left.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a851a8a385718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram727_run0 : Option (Grid 11) := box17503_10_gram727_run0Rows.map Grid.ofRows
private theorem box17503_10_gram727_run0_eq : (box17503_10_gram726_left.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a851a8a385718387a184a140a1a381a081)) = box17503_10_gram727_run0 := by decide +kernel

private def box17503_10_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram727_run0.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a8))).map Grid.toRows)
private def box17503_10_gram727_run8 : Option (Grid 11) := box17503_10_gram727_run8Rows.map Grid.ofRows
private theorem box17503_10_gram727_run8_eq : (box17503_10_gram727_run0.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a8)) = box17503_10_gram727_run8 := by decide +kernel

private def box17503_10_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram727_run8.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a1))).map Grid.toRows)
private def box17503_10_gram727_run16 : Option (Grid 11) := box17503_10_gram727_run16Rows.map Grid.ofRows
private theorem box17503_10_gram727_run16_eq : (box17503_10_gram727_run8.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a1)) = box17503_10_gram727_run16 := by decide +kernel

private def box17503_10_gram727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram727_run16.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041))).map Grid.toRows)
private def box17503_10_gram727_run24 : Option (Grid 11) := box17503_10_gram727_run24Rows.map Grid.ofRows
private theorem box17503_10_gram727_run24_eq : (box17503_10_gram727_run16.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041)) = box17503_10_gram727_run24 := by decide +kernel

private def box17503_10_gram727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram727_run24.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a1))).map Grid.toRows)
private def box17503_10_gram727_run32 : Option (Grid 11) := box17503_10_gram727_run32Rows.map Grid.ofRows
private theorem box17503_10_gram727_run32_eq : (box17503_10_gram727_run24.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a1)) = box17503_10_gram727_run32 := by decide +kernel

private def box17503_10_gram727_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram727_run32.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a096))).map Grid.toRows)
private def box17503_10_gram727_run40 : Option (Grid 11) := box17503_10_gram727_run40Rows.map Grid.ofRows
private theorem box17503_10_gram727_run40_eq : (box17503_10_gram727_run32.bind (run row17503Orientation.signs 8 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a096)) = box17503_10_gram727_run40 := by decide +kernel

private def box17503_10_gram727_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram727_run40.bind (run row17503Orientation.signs 6 0x50a8a09880a5a08550435062))).map Grid.toRows)
private def box17503_10_gram727_run48 : Option (Grid 11) := box17503_10_gram727_run48Rows.map Grid.ofRows
private theorem box17503_10_gram727_run48_eq : (box17503_10_gram727_run40.bind (run row17503Orientation.signs 6 0x50a8a09880a5a08550435062)) = box17503_10_gram727_run48 := by decide +kernel

private theorem box17503_10_gram727_run : box17503_10_gram726_left.bind (run row17503Orientation.signs 54 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a851a8a385718387a184a140a1a381a081) = box17503_10_gram727_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a851a8a385718387a184a140a1a381a081 box17503_10_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a8 box17503_10_gram727_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a1 box17503_10_gram727_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041 box17503_10_gram727_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a1 box17503_10_gram727_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a096 box17503_10_gram727_run40_eq (box17503_10_gram727_run48_eq))))))

def box17503_10_gram727 : Tree 11 := .close 54 0x50a8a09880a5a0855043506240a1608165718690612061a960a9a09690766052a6718671657161a9504375a154a1a67153a85198a385619495a3a041403161a953a864a7a697a38597a174a193814381a371a941703195a853a891a851a8a385718387a184a140a1a381a081
private theorem box17503_10_gram727_checked : box17503_10_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram726_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram727_run (by decide +kernel)

private def box17503_10_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram726_right.bind (run row17503Orientation.signs 5 0xa385504354a153a851a8))).map Grid.toRows)
private def box17503_10_gram728_run0 : Option (Grid 11) := box17503_10_gram728_run0Rows.map Grid.ofRows
private theorem box17503_10_gram728_run0_eq : (box17503_10_gram726_right.bind (run row17503Orientation.signs 5 0xa385504354a153a851a8)) = box17503_10_gram728_run0 := by decide +kernel

private theorem box17503_10_gram728_run : box17503_10_gram726_right.bind (run row17503Orientation.signs 5 0xa385504354a153a851a8) = box17503_10_gram728_run0 :=
  box17503_10_gram728_run0_eq

private def box17503_10_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram728_run0 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram728_left : Option (Grid 11) := box17503_10_gram728_leftRows.map Grid.ofRows
private theorem box17503_10_gram728_left_eq : splitChild? row17503Orientation.signs box17503_10_gram728_run0 0 0 1 8 (138186364133098) false = box17503_10_gram728_left := by decide +kernel

private def box17503_10_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram728_run0 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram728_right : Option (Grid 11) := box17503_10_gram728_rightRows.map Grid.ofRows
private theorem box17503_10_gram728_right_eq : splitChild? row17503Orientation.signs box17503_10_gram728_run0 0 0 1 8 (138186364133098) true = box17503_10_gram728_right := by decide +kernel

private def box17503_10_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram728_left.bind (run row17503Orientation.signs 8 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1a0814081a03153a8718384a1a3818031))).map Grid.toRows)
private def box17503_10_gram729_run0 : Option (Grid 11) := box17503_10_gram729_run0Rows.map Grid.ofRows
private theorem box17503_10_gram729_run0_eq : (box17503_10_gram728_left.bind (run row17503Orientation.signs 8 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1a0814081a03153a8718384a1a3818031)) = box17503_10_gram729_run0 := by decide +kernel

private def box17503_10_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram729_run0.bind (run row17503Orientation.signs 8 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1))).map Grid.toRows)
private def box17503_10_gram729_run8 : Option (Grid 11) := box17503_10_gram729_run8Rows.map Grid.ofRows
private theorem box17503_10_gram729_run8_eq : (box17503_10_gram729_run0.bind (run row17503Orientation.signs 8 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1)) = box17503_10_gram729_run8 := by decide +kernel

private def box17503_10_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram729_run8.bind (run row17503Orientation.signs 8 0x4296927692a17251648042802180605275a1))).map Grid.toRows)
private def box17503_10_gram729_run16 : Option (Grid 11) := box17503_10_gram729_run16Rows.map Grid.ofRows
private theorem box17503_10_gram729_run16_eq : (box17503_10_gram729_run8.bind (run row17503Orientation.signs 8 0x4296927692a17251648042802180605275a1)) = box17503_10_gram729_run16 := by decide +kernel

private def box17503_10_gram729_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram729_run16.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_10_gram729_run24 : Option (Grid 11) := box17503_10_gram729_run24Rows.map Grid.ofRows
private theorem box17503_10_gram729_run24_eq : (box17503_10_gram729_run16.bind (run row17503Orientation.signs 1 0x4296)) = box17503_10_gram729_run24 := by decide +kernel

private theorem box17503_10_gram729_run : box17503_10_gram728_left.bind (run row17503Orientation.signs 25 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1a0814081a03153a8718384a1a3818031) = box17503_10_gram729_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1a0814081a03153a8718384a1a3818031 box17503_10_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1 box17503_10_gram729_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927692a17251648042802180605275a1 box17503_10_gram729_run16_eq (box17503_10_gram729_run24_eq)))

def box17503_10_gram729 : Tree 11 := .close 25 0x4296927692a17251648042802180605275a142a1a25142a021a051a850a8518397a1a0814081a03153a8718384a1a3818031
private theorem box17503_10_gram729_checked : box17503_10_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram728_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram729_run (by decide +kernel)

private def box17503_10_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram728_right.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a851a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_10_gram730_run0 : Option (Grid 11) := box17503_10_gram730_run0Rows.map Grid.ofRows
private theorem box17503_10_gram730_run0_eq : (box17503_10_gram728_right.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a851a8718387a184a1a381a08190818031)) = box17503_10_gram730_run0 := by decide +kernel

private def box17503_10_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram730_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a8))).map Grid.toRows)
private def box17503_10_gram730_run8 : Option (Grid 11) := box17503_10_gram730_run8Rows.map Grid.ofRows
private theorem box17503_10_gram730_run8_eq : (box17503_10_gram730_run0.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a8)) = box17503_10_gram730_run8 := by decide +kernel

private def box17503_10_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram730_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a1))).map Grid.toRows)
private def box17503_10_gram730_run16 : Option (Grid 11) := box17503_10_gram730_run16Rows.map Grid.ofRows
private theorem box17503_10_gram730_run16_eq : (box17503_10_gram730_run8.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a1)) = box17503_10_gram730_run16 := by decide +kernel

private def box17503_10_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram730_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1))).map Grid.toRows)
private def box17503_10_gram730_run24 : Option (Grid 11) := box17503_10_gram730_run24Rows.map Grid.ofRows
private theorem box17503_10_gram730_run24_eq : (box17503_10_gram730_run16.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1)) = box17503_10_gram730_run24 := by decide +kernel

private def box17503_10_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram730_run24.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671))).map Grid.toRows)
private def box17503_10_gram730_run32 : Option (Grid 11) := box17503_10_gram730_run32Rows.map Grid.ofRows
private theorem box17503_10_gram730_run32_eq : (box17503_10_gram730_run24.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671)) = box17503_10_gram730_run32 := by decide +kernel

private def box17503_10_gram730_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram730_run32.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052))).map Grid.toRows)
private def box17503_10_gram730_run40 : Option (Grid 11) := box17503_10_gram730_run40Rows.map Grid.ofRows
private theorem box17503_10_gram730_run40_eq : (box17503_10_gram730_run32.bind (run row17503Orientation.signs 8 0x6052608165718690613060a950a8a096907661946052)) = box17503_10_gram730_run40 := by decide +kernel

private def box17503_10_gram730_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram730_run40.bind (run row17503Orientation.signs 3 0x605260816571))).map Grid.toRows)
private def box17503_10_gram730_run48 : Option (Grid 11) := box17503_10_gram730_run48Rows.map Grid.ofRows
private theorem box17503_10_gram730_run48_eq : (box17503_10_gram730_run40.bind (run row17503Orientation.signs 3 0x605260816571)) = box17503_10_gram730_run48 := by decide +kernel

private theorem box17503_10_gram730_run : box17503_10_gram728_right.bind (run row17503Orientation.signs 51 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a851a8718387a184a1a381a08190818031) = box17503_10_gram730_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a851a8718387a184a1a381a08190818031 box17503_10_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a8 box17503_10_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a1 box17503_10_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1 box17503_10_gram730_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671 box17503_10_gram730_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x6052608165718690613060a950a8a096907661946052 box17503_10_gram730_run40_eq (box17503_10_gram730_run48_eq))))))

def box17503_10_gram730 : Tree 11 := .close 51 0x6052608165718690613060a950a8a096907661946052a6716571648063806120605275a18671657121a050a851986194954375a154a1a041403161a9519864a7a697954397a174a154a193814381a941703153a891a851a8718387a184a1a381a08190818031
private theorem box17503_10_gram730_checked : box17503_10_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram728_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram730_run (by decide +kernel)

def box17503_10_gram728 : Tree 11 := .split 5 0xa385504354a153a851a8 1 8 (138186364133098) box17503_10_gram729 box17503_10_gram730
private theorem box17503_10_gram728_checked : box17503_10_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram726_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram728_run box17503_10_gram728_left_eq box17503_10_gram728_right_eq box17503_10_gram729_checked box17503_10_gram730_checked

def box17503_10_gram726 : Tree 11 := .split 7 0x53a840314381908190a1a371a941 8 10 (-161370278254331) box17503_10_gram727 box17503_10_gram728
private theorem box17503_10_gram726_checked : box17503_10_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram725_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram726_run box17503_10_gram726_left_eq box17503_10_gram726_right_eq box17503_10_gram727_checked box17503_10_gram728_checked

private def box17503_10_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram725_right.bind (run row17503Orientation.signs 8 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a891a851a891a4718387a184a140a1a081))).map Grid.toRows)
private def box17503_10_gram731_run0 : Option (Grid 11) := box17503_10_gram731_run0Rows.map Grid.ofRows
private theorem box17503_10_gram731_run0_eq : (box17503_10_gram725_right.bind (run row17503Orientation.signs 8 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a891a851a891a4718387a184a140a1a081)) = box17503_10_gram731_run0 := by decide +kernel

private def box17503_10_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram731_run0.bind (run row17503Orientation.signs 8 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a8))).map Grid.toRows)
private def box17503_10_gram731_run8 : Option (Grid 11) := box17503_10_gram731_run8Rows.map Grid.ofRows
private theorem box17503_10_gram731_run8_eq : (box17503_10_gram731_run0.bind (run row17503Orientation.signs 8 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a8)) = box17503_10_gram731_run8 := by decide +kernel

private def box17503_10_gram731_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram731_run8.bind (run row17503Orientation.signs 8 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1))).map Grid.toRows)
private def box17503_10_gram731_run16 : Option (Grid 11) := box17503_10_gram731_run16Rows.map Grid.ofRows
private theorem box17503_10_gram731_run16_eq : (box17503_10_gram731_run8.bind (run row17503Orientation.signs 8 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1)) = box17503_10_gram731_run16 := by decide +kernel

private def box17503_10_gram731_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram731_run16.bind (run row17503Orientation.signs 5 0x75a15198a385619495a3))).map Grid.toRows)
private def box17503_10_gram731_run24 : Option (Grid 11) := box17503_10_gram731_run24Rows.map Grid.ofRows
private theorem box17503_10_gram731_run24_eq : (box17503_10_gram731_run16.bind (run row17503Orientation.signs 5 0x75a15198a385619495a3)) = box17503_10_gram731_run24 := by decide +kernel

private theorem box17503_10_gram731_run : box17503_10_gram725_right.bind (run row17503Orientation.signs 29 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a891a851a891a4718387a184a140a1a081) = box17503_10_gram731_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a891a851a891a4718387a184a140a1a081 box17503_10_gram731_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a8 box17503_10_gram731_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1 box17503_10_gram731_run16_eq (box17503_10_gram731_run24_eq)))

private def box17503_10_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram731_run24 0 0 8 10 (-161370278254331) false).map Grid.toRows)
private def box17503_10_gram731_left : Option (Grid 11) := box17503_10_gram731_leftRows.map Grid.ofRows
private theorem box17503_10_gram731_left_eq : splitChild? row17503Orientation.signs box17503_10_gram731_run24 0 0 8 10 (-161370278254331) false = box17503_10_gram731_left := by decide +kernel

private def box17503_10_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram731_run24 0 0 8 10 (-161370278254331) true).map Grid.toRows)
private def box17503_10_gram731_right : Option (Grid 11) := box17503_10_gram731_rightRows.map Grid.ofRows
private theorem box17503_10_gram731_right_eq : splitChild? row17503Orientation.signs box17503_10_gram731_run24 0 0 8 10 (-161370278254331) true = box17503_10_gram731_right := by decide +kernel

private def box17503_10_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram731_left.bind (run row17503Orientation.signs 8 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a991a851a850a8a0987183504387a1a081))).map Grid.toRows)
private def box17503_10_gram732_run0 : Option (Grid 11) := box17503_10_gram732_run0Rows.map Grid.ofRows
private theorem box17503_10_gram732_run0_eq : (box17503_10_gram731_left.bind (run row17503Orientation.signs 8 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a991a851a850a8a0987183504387a1a081)) = box17503_10_gram732_run0 := by decide +kernel

private def box17503_10_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram732_run0.bind (run row17503Orientation.signs 8 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a9))).map Grid.toRows)
private def box17503_10_gram732_run8 : Option (Grid 11) := box17503_10_gram732_run8Rows.map Grid.ofRows
private theorem box17503_10_gram732_run8_eq : (box17503_10_gram732_run0.bind (run row17503Orientation.signs 8 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a9)) = box17503_10_gram732_run8 := by decide +kernel

private def box17503_10_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram732_run8.bind (run row17503Orientation.signs 8 0x6052608165718690652061a960a950989076))).map Grid.toRows)
private def box17503_10_gram732_run16 : Option (Grid 11) := box17503_10_gram732_run16Rows.map Grid.ofRows
private theorem box17503_10_gram732_run16_eq : (box17503_10_gram732_run8.bind (run row17503Orientation.signs 8 0x6052608165718690652061a960a950989076)) = box17503_10_gram732_run16 := by decide +kernel

private def box17503_10_gram732_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram732_run16.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_10_gram732_run24 : Option (Grid 11) := box17503_10_gram732_run24Rows.map Grid.ofRows
private theorem box17503_10_gram732_run24_eq : (box17503_10_gram732_run16.bind (run row17503Orientation.signs 1 0x6052)) = box17503_10_gram732_run24 := by decide +kernel

private theorem box17503_10_gram732_run : box17503_10_gram731_left.bind (run row17503Orientation.signs 25 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a991a851a850a8a0987183504387a1a081) = box17503_10_gram732_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a991a851a850a8a0987183504387a1a081 box17503_10_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a9 box17503_10_gram732_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x6052608165718690652061a960a950989076 box17503_10_gram732_run16_eq (box17503_10_gram732_run24_eq)))

def box17503_10_gram732 : Tree 11 := .close 25 0x6052608165718690652061a960a95098907695a3605297a1a6716571a941703161a991a851a850a8a0987183504387a1a081
private theorem box17503_10_gram732_checked : box17503_10_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram732_run (by decide +kernel)

private def box17503_10_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram731_right.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a3504375a154a153a85198a38595a853a851a8))).map Grid.toRows)
private def box17503_10_gram733_run0 : Option (Grid 11) := box17503_10_gram733_run0Rows.map Grid.ofRows
private theorem box17503_10_gram733_run0_eq : (box17503_10_gram731_right.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a3504375a154a153a85198a38595a853a851a8)) = box17503_10_gram733_run0 := by decide +kernel

private def box17503_10_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_run0.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a35043))).map Grid.toRows)
private def box17503_10_gram733_run8 : Option (Grid 11) := box17503_10_gram733_run8Rows.map Grid.ofRows
private theorem box17503_10_gram733_run8_eq : (box17503_10_gram733_run0.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a35043)) = box17503_10_gram733_run8 := by decide +kernel

private def box17503_10_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_run8.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043))).map Grid.toRows)
private def box17503_10_gram733_run16 : Option (Grid 11) := box17503_10_gram733_run16Rows.map Grid.ofRows
private theorem box17503_10_gram733_run16_eq : (box17503_10_gram733_run8.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043)) = box17503_10_gram733_run16 := by decide +kernel

private def box17503_10_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_run16.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043))).map Grid.toRows)
private def box17503_10_gram733_run24 : Option (Grid 11) := box17503_10_gram733_run24Rows.map Grid.ofRows
private theorem box17503_10_gram733_run24_eq : (box17503_10_gram733_run16.bind (run row17503Orientation.signs 8 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043)) = box17503_10_gram733_run24 := by decide +kernel

private def box17503_10_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_run24.bind (run row17503Orientation.signs 8 0x61946052867165716480612061946052867165716480612061946052657164806120605286716571))).map Grid.toRows)
private def box17503_10_gram733_run32 : Option (Grid 11) := box17503_10_gram733_run32Rows.map Grid.ofRows
private theorem box17503_10_gram733_run32_eq : (box17503_10_gram733_run24.bind (run row17503Orientation.signs 8 0x61946052867165716480612061946052867165716480612061946052657164806120605286716571)) = box17503_10_gram733_run32 := by decide +kernel

private def box17503_10_gram733_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_run32.bind (run row17503Orientation.signs 8 0x619460528671657164806120619460528671657164806120))).map Grid.toRows)
private def box17503_10_gram733_run40 : Option (Grid 11) := box17503_10_gram733_run40Rows.map Grid.ofRows
private theorem box17503_10_gram733_run40_eq : (box17503_10_gram733_run32.bind (run row17503Orientation.signs 8 0x619460528671657164806120619460528671657164806120)) = box17503_10_gram733_run40 := by decide +kernel

private def box17503_10_gram733_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_run40.bind (run row17503Orientation.signs 4 0x6194605286716571))).map Grid.toRows)
private def box17503_10_gram733_run48 : Option (Grid 11) := box17503_10_gram733_run48Rows.map Grid.ofRows
private theorem box17503_10_gram733_run48_eq : (box17503_10_gram733_run40.bind (run row17503Orientation.signs 4 0x6194605286716571)) = box17503_10_gram733_run48 := by decide +kernel

private theorem box17503_10_gram733_run : box17503_10_gram731_right.bind (run row17503Orientation.signs 52 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a3504375a154a153a85198a38595a853a851a8) = box17503_10_gram733_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a3504375a154a153a85198a38595a853a851a8 box17503_10_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a35043 box17503_10_gram733_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043 box17503_10_gram733_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043 box17503_10_gram733_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x61946052867165716480612061946052867165716480612061946052657164806120605286716571 box17503_10_gram733_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x619460528671657164806120619460528671657164806120 box17503_10_gram733_run40_eq (box17503_10_gram733_run48_eq))))))

private def box17503_10_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram733_run48 0 0 1 8 (138186364133098) false).map Grid.toRows)
private def box17503_10_gram733_left : Option (Grid 11) := box17503_10_gram733_leftRows.map Grid.ofRows
private theorem box17503_10_gram733_left_eq : splitChild? row17503Orientation.signs box17503_10_gram733_run48 0 0 1 8 (138186364133098) false = box17503_10_gram733_left := by decide +kernel

private def box17503_10_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram733_run48 0 0 1 8 (138186364133098) true).map Grid.toRows)
private def box17503_10_gram733_right : Option (Grid 11) := box17503_10_gram733_rightRows.map Grid.ofRows
private theorem box17503_10_gram733_right_eq : splitChild? row17503Orientation.signs box17503_10_gram733_run48 0 0 1 8 (138186364133098) true = box17503_10_gram733_right := by decide +kernel

private def box17503_10_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_left.bind (run row17503Orientation.signs 8 0x86308610631060a990a8a098a096907661946084605290814081a67186716571803164806120))).map Grid.toRows)
private def box17503_10_gram734_run0 : Option (Grid 11) := box17503_10_gram734_run0Rows.map Grid.ofRows
private theorem box17503_10_gram734_run0_eq : (box17503_10_gram733_left.bind (run row17503Orientation.signs 8 0x86308610631060a990a8a098a096907661946084605290814081a67186716571803164806120)) = box17503_10_gram734_run0 := by decide +kernel

private def box17503_10_gram734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram734_run0.bind (run row17503Orientation.signs 8 0x86308610631060a990a8a098a0969076619460846052))).map Grid.toRows)
private def box17503_10_gram734_run8 : Option (Grid 11) := box17503_10_gram734_run8Rows.map Grid.ofRows
private theorem box17503_10_gram734_run8_eq : (box17503_10_gram734_run0.bind (run row17503Orientation.signs 8 0x86308610631060a990a8a098a0969076619460846052)) = box17503_10_gram734_run8 := by decide +kernel

private def box17503_10_gram734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram734_run8.bind (run row17503Orientation.signs 3 0x863086106310))).map Grid.toRows)
private def box17503_10_gram734_run16 : Option (Grid 11) := box17503_10_gram734_run16Rows.map Grid.ofRows
private theorem box17503_10_gram734_run16_eq : (box17503_10_gram734_run8.bind (run row17503Orientation.signs 3 0x863086106310)) = box17503_10_gram734_run16 := by decide +kernel

private theorem box17503_10_gram734_run : box17503_10_gram733_left.bind (run row17503Orientation.signs 19 0x86308610631060a990a8a098a096907661946084605290814081a67186716571803164806120) = box17503_10_gram734_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x86308610631060a990a8a098a096907661946084605290814081a67186716571803164806120 box17503_10_gram734_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x86308610631060a990a8a098a0969076619460846052 box17503_10_gram734_run8_eq (box17503_10_gram734_run16_eq))

def box17503_10_gram734 : Tree 11 := .close 19 0x86308610631060a990a8a098a096907661946084605290814081a67186716571803164806120
private theorem box17503_10_gram734_checked : box17503_10_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram733_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram734_run (by decide +kernel)

private def box17503_10_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram733_right.bind (run row17503Orientation.signs 8 0x652151a021a061806130a21061a960a9a098a0969076605270a1a0819081a6718671657180316120))).map Grid.toRows)
private def box17503_10_gram735_run0 : Option (Grid 11) := box17503_10_gram735_run0Rows.map Grid.ofRows
private theorem box17503_10_gram735_run0_eq : (box17503_10_gram733_right.bind (run row17503Orientation.signs 8 0x652151a021a061806130a21061a960a9a098a0969076605270a1a0819081a6718671657180316120)) = box17503_10_gram735_run0 := by decide +kernel

private def box17503_10_gram735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram735_run0.bind (run row17503Orientation.signs 8 0x652151a021a061806130a21061a960a9a098a09690766052))).map Grid.toRows)
private def box17503_10_gram735_run8 : Option (Grid 11) := box17503_10_gram735_run8Rows.map Grid.ofRows
private theorem box17503_10_gram735_run8_eq : (box17503_10_gram735_run0.bind (run row17503Orientation.signs 8 0x652151a021a061806130a21061a960a9a098a09690766052)) = box17503_10_gram735_run8 := by decide +kernel

private def box17503_10_gram735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram735_run8.bind (run row17503Orientation.signs 4 0x652151a021a06180))).map Grid.toRows)
private def box17503_10_gram735_run16 : Option (Grid 11) := box17503_10_gram735_run16Rows.map Grid.ofRows
private theorem box17503_10_gram735_run16_eq : (box17503_10_gram735_run8.bind (run row17503Orientation.signs 4 0x652151a021a06180)) = box17503_10_gram735_run16 := by decide +kernel

private theorem box17503_10_gram735_run : box17503_10_gram733_right.bind (run row17503Orientation.signs 20 0x652151a021a061806130a21061a960a9a098a0969076605270a1a0819081a6718671657180316120) = box17503_10_gram735_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x652151a021a061806130a21061a960a9a098a0969076605270a1a0819081a6718671657180316120 box17503_10_gram735_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x652151a021a061806130a21061a960a9a098a09690766052 box17503_10_gram735_run8_eq (box17503_10_gram735_run16_eq))

def box17503_10_gram735 : Tree 11 := .close 20 0x652151a021a061806130a21061a960a9a098a0969076605270a1a0819081a6718671657180316120
private theorem box17503_10_gram735_checked : box17503_10_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram733_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram735_run (by decide +kernel)

def box17503_10_gram733 : Tree 11 := .split 52 0x6194605286716571648061206194605286716571648061206194605265716480612060528671657161206052657161206052657161205043605254a1657161206052657161205043605275a1657153a85198a38595a3504375a154a153a85198a38595a853a851a8 1 8 (138186364133098) box17503_10_gram734 box17503_10_gram735
private theorem box17503_10_gram733_checked : box17503_10_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram731_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram733_run box17503_10_gram733_left_eq box17503_10_gram733_right_eq box17503_10_gram734_checked box17503_10_gram735_checked

def box17503_10_gram731 : Tree 11 := .split 29 0x75a15198a385619495a3403164a961a953a8a697a38597a154a1938143819081a371a941903175a853a891a851a891a4718387a184a140a1a081 8 10 (-161370278254331) box17503_10_gram732 box17503_10_gram733
private theorem box17503_10_gram731_checked : box17503_10_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram725_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram731_run box17503_10_gram731_left_eq box17503_10_gram731_right_eq box17503_10_gram732_checked box17503_10_gram733_checked

def box17503_10_gram725 : Tree 11 := .split 9 0x91a87483908387a184a193814381a0818031 1 10 (111268983051703) box17503_10_gram726 box17503_10_gram731
private theorem box17503_10_gram725_checked : box17503_10_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram709_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram725_run box17503_10_gram725_left_eq box17503_10_gram725_right_eq box17503_10_gram726_checked box17503_10_gram731_checked

def box17503_10_gram709 : Tree 11 := .split 3 0x91a882a5a285 1 8 (126034387028458) box17503_10_gram710 box17503_10_gram725
private theorem box17503_10_gram709_checked : box17503_10_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram703_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram709_run box17503_10_gram709_left_eq box17503_10_gram709_right_eq box17503_10_gram710_checked box17503_10_gram725_checked

def box17503_10_gram703 : Tree 11 := .split 1 0x84a1 8 10 (-173895602054987) box17503_10_gram704 box17503_10_gram709
theorem box17503_10_gram703_checked : box17503_10_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram702_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram703_run box17503_10_gram703_left_eq box17503_10_gram703_right_eq box17503_10_gram704_checked box17503_10_gram709_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
