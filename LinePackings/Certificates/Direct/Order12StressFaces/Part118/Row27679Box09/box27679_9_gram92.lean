module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box09.Bounds

/-! # Gram checks for row 27679 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram80_right.bind (run row27679Orientation.signs 7 0xb490b083b3849043804354314031))).map Grid.toRows)
private def box27679_9_gram92_run0 : Option (Grid 12) := box27679_9_gram92_run0Rows.map Grid.ofRows
private theorem box27679_9_gram92_run0_eq : (box27679_9_gram80_right.bind (run row27679Orientation.signs 7 0xb490b083b3849043804354314031)) = box27679_9_gram92_run0 := by decide +kernel

private theorem box27679_9_gram92_run : box27679_9_gram80_right.bind (run row27679Orientation.signs 7 0xb490b083b3849043804354314031) = box27679_9_gram92_run0 :=
  box27679_9_gram92_run0_eq

private def box27679_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram92_run0 0 0 1 7 (-108578567222877) false).map Grid.toRows)
private def box27679_9_gram92_left : Option (Grid 12) := box27679_9_gram92_leftRows.map Grid.ofRows
private theorem box27679_9_gram92_left_eq : splitChild? row27679Orientation.signs box27679_9_gram92_run0 0 0 1 7 (-108578567222877) false = box27679_9_gram92_left := by decide +kernel

private def box27679_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram92_run0 0 0 1 7 (-108578567222877) true).map Grid.toRows)
private def box27679_9_gram92_right : Option (Grid 12) := box27679_9_gram92_rightRows.map Grid.ofRows
private theorem box27679_9_gram92_right_eq : splitChild? row27679Orientation.signs box27679_9_gram92_run0 0 0 1 7 (-108578567222877) true = box27679_9_gram92_right := by decide +kernel

private def box27679_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram92_left.bind (run row27679Orientation.signs 11 0x75bab543547175bab5435471b7909740327170417531))).map Grid.toRows)
private def box27679_9_gram93_run0 : Option (Grid 12) := box27679_9_gram93_run0Rows.map Grid.ofRows
private theorem box27679_9_gram93_run0_eq : (box27679_9_gram92_left.bind (run row27679Orientation.signs 11 0x75bab543547175bab5435471b7909740327170417531)) = box27679_9_gram93_run0 := by decide +kernel

private theorem box27679_9_gram93_run : box27679_9_gram92_left.bind (run row27679Orientation.signs 11 0x75bab543547175bab5435471b7909740327170417531) = box27679_9_gram93_run0 :=
  box27679_9_gram93_run0_eq

private def box27679_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram93_run0 0 0 3 4 (161739636158124) false).map Grid.toRows)
private def box27679_9_gram93_left : Option (Grid 12) := box27679_9_gram93_leftRows.map Grid.ofRows
private theorem box27679_9_gram93_left_eq : splitChild? row27679Orientation.signs box27679_9_gram93_run0 0 0 3 4 (161739636158124) false = box27679_9_gram93_left := by decide +kernel

private def box27679_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram93_run0 0 0 3 4 (161739636158124) true).map Grid.toRows)
private def box27679_9_gram93_right : Option (Grid 12) := box27679_9_gram93_rightRows.map Grid.ofRows
private theorem box27679_9_gram93_right_eq : splitChild? row27679Orientation.signs box27679_9_gram93_run0 0 0 3 4 (161739636158124) true = box27679_9_gram93_right := by decide +kernel

private def box27679_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram93_left.bind (run row27679Orientation.signs 11 0x75bab7909740b5439143904380435471704154314031))).map Grid.toRows)
private def box27679_9_gram94_run0 : Option (Grid 12) := box27679_9_gram94_run0Rows.map Grid.ofRows
private theorem box27679_9_gram94_run0_eq : (box27679_9_gram93_left.bind (run row27679Orientation.signs 11 0x75bab7909740b5439143904380435471704154314031)) = box27679_9_gram94_run0 := by decide +kernel

private theorem box27679_9_gram94_run : box27679_9_gram93_left.bind (run row27679Orientation.signs 11 0x75bab7909740b5439143904380435471704154314031) = box27679_9_gram94_run0 :=
  box27679_9_gram94_run0_eq

private def box27679_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram94_run0 0 0 1 7 (-113315298354042) false).map Grid.toRows)
private def box27679_9_gram94_left : Option (Grid 12) := box27679_9_gram94_leftRows.map Grid.ofRows
private theorem box27679_9_gram94_left_eq : splitChild? row27679Orientation.signs box27679_9_gram94_run0 0 0 1 7 (-113315298354042) false = box27679_9_gram94_left := by decide +kernel

private def box27679_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram94_run0 0 0 1 7 (-113315298354042) true).map Grid.toRows)
private def box27679_9_gram94_right : Option (Grid 12) := box27679_9_gram94_rightRows.map Grid.ofRows
private theorem box27679_9_gram94_right_eq : splitChild? row27679Orientation.signs box27679_9_gram94_run0 0 0 1 7 (-113315298354042) true = box27679_9_gram94_right := by decide +kernel

private def box27679_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram94_left.bind (run row27679Orientation.signs 23 0x7352537175ba5296527395717531b790927032709740b540b084847380735471327197417341704150417531b490))).map Grid.toRows)
private def box27679_9_gram95_run0 : Option (Grid 12) := box27679_9_gram95_run0Rows.map Grid.ofRows
private theorem box27679_9_gram95_run0_eq : (box27679_9_gram94_left.bind (run row27679Orientation.signs 23 0x7352537175ba5296527395717531b790927032709740b540b084847380735471327197417341704150417531b490)) = box27679_9_gram95_run0 := by decide +kernel

private theorem box27679_9_gram95_run : box27679_9_gram94_left.bind (run row27679Orientation.signs 23 0x7352537175ba5296527395717531b790927032709740b540b084847380735471327197417341704150417531b490) = box27679_9_gram95_run0 :=
  box27679_9_gram95_run0_eq

def box27679_9_gram95 : Tree 12 := .close 23 0x7352537175ba5296527395717531b790927032709740b540b084847380735471327197417341704150417531b490
private theorem box27679_9_gram95_checked : box27679_9_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram95_run (by decide +kernel)

private def box27679_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram94_right.bind (run row27679Orientation.signs 25 0x7352527175bab5a775965296217376329571b790927032709740b540b084847352738073547132719741734170415041b490))).map Grid.toRows)
private def box27679_9_gram96_run0 : Option (Grid 12) := box27679_9_gram96_run0Rows.map Grid.ofRows
private theorem box27679_9_gram96_run0_eq : (box27679_9_gram94_right.bind (run row27679Orientation.signs 25 0x7352527175bab5a775965296217376329571b790927032709740b540b084847352738073547132719741734170415041b490)) = box27679_9_gram96_run0 := by decide +kernel

private theorem box27679_9_gram96_run : box27679_9_gram94_right.bind (run row27679Orientation.signs 25 0x7352527175bab5a775965296217376329571b790927032709740b540b084847352738073547132719741734170415041b490) = box27679_9_gram96_run0 :=
  box27679_9_gram96_run0_eq

def box27679_9_gram96 : Tree 12 := .close 25 0x7352527175bab5a775965296217376329571b790927032709740b540b084847352738073547132719741734170415041b490
private theorem box27679_9_gram96_checked : box27679_9_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram96_run (by decide +kernel)

def box27679_9_gram94 : Tree 12 := .split 11 0x75bab7909740b5439143904380435471704154314031 1 7 (-113315298354042) box27679_9_gram95 box27679_9_gram96
private theorem box27679_9_gram94_checked : box27679_9_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram94_run box27679_9_gram94_left_eq box27679_9_gram94_right_eq box27679_9_gram95_checked box27679_9_gram96_checked

private def box27679_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram93_right.bind (run row27679Orientation.signs 32 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b0847532957185715471b790b490927075ba5296b584b0849571547197418541b790b49092703270974075bab084b793819384739843b54391439043804354717341704154314031))).map Grid.toRows)
private def box27679_9_gram97_run0 : Option (Grid 12) := box27679_9_gram97_run0Rows.map Grid.ofRows
private theorem box27679_9_gram97_run0_eq : (box27679_9_gram93_right.bind (run row27679Orientation.signs 32 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b0847532957185715471b790b490927075ba5296b584b0849571547197418541b790b49092703270974075bab084b793819384739843b54391439043804354717341704154314031)) = box27679_9_gram97_run0 := by decide +kernel

private def box27679_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram97_run0.bind (run row27679Orientation.signs 22 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b084753295718571))).map Grid.toRows)
private def box27679_9_gram97_run32 : Option (Grid 12) := box27679_9_gram97_run32Rows.map Grid.ofRows
private theorem box27679_9_gram97_run32_eq : (box27679_9_gram97_run0.bind (run row27679Orientation.signs 22 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b084753295718571)) = box27679_9_gram97_run32 := by decide +kernel

private theorem box27679_9_gram97_run : box27679_9_gram93_right.bind (run row27679Orientation.signs 54 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b0847532957185715471b790b490927075ba5296b584b0849571547197418541b790b49092703270974075bab084b793819384739843b54391439043804354717341704154314031) = box27679_9_gram97_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b0847532957185715471b790b490927075ba5296b584b0849571547197418541b790b49092703270974075bab084b793819384739843b54391439043804354717341704154314031 box27679_9_gram97_run0_eq (box27679_9_gram97_run32_eq)

def box27679_9_gram97 : Tree 12 := .close 54 0x7352537175bab5a7329752969265b58452739571857154715371b790b49075ba5296b584b0847532957185715471b790b490927075ba5296b584b0849571547197418541b790b49092703270974075bab084b793819384739843b54391439043804354717341704154314031
private theorem box27679_9_gram97_checked : box27679_9_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram93_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram97_run (by decide +kernel)

def box27679_9_gram93 : Tree 12 := .split 11 0x75bab543547175bab5435471b7909740327170417531 3 4 (161739636158124) box27679_9_gram94 box27679_9_gram97
private theorem box27679_9_gram93_checked : box27679_9_gram93.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram92_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram93_run box27679_9_gram93_left_eq box27679_9_gram93_right_eq box27679_9_gram94_checked box27679_9_gram97_checked

private def box27679_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram92_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_9_gram98_run0 : Option (Grid 12) := box27679_9_gram98_run0Rows.map Grid.ofRows
private theorem box27679_9_gram98_run0_eq : (box27679_9_gram92_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_9_gram98_run0 := by decide +kernel

private theorem box27679_9_gram98_run : box27679_9_gram92_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_9_gram98_run0 :=
  box27679_9_gram98_run0_eq

private def box27679_9_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram98_run0 0 0 3 4 (161739636158124) false).map Grid.toRows)
private def box27679_9_gram98_left : Option (Grid 12) := box27679_9_gram98_leftRows.map Grid.ofRows
private theorem box27679_9_gram98_left_eq : splitChild? row27679Orientation.signs box27679_9_gram98_run0 0 0 3 4 (161739636158124) false = box27679_9_gram98_left := by decide +kernel

private def box27679_9_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram98_run0 0 0 3 4 (161739636158124) true).map Grid.toRows)
private def box27679_9_gram98_right : Option (Grid 12) := box27679_9_gram98_rightRows.map Grid.ofRows
private theorem box27679_9_gram98_right_eq : splitChild? row27679Orientation.signs box27679_9_gram98_run0 0 0 3 4 (161739636158124) true = box27679_9_gram98_right := by decide +kernel

private def box27679_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram98_left.bind (run row27679Orientation.signs 32 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b49075baa387a0875296b084b54395715471b790b490927075baa897a397a097b08497419831b790b49032709740819384739843b543914390438043734170414031))).map Grid.toRows)
private def box27679_9_gram99_run0 : Option (Grid 12) := box27679_9_gram99_run0Rows.map Grid.ofRows
private theorem box27679_9_gram99_run0_eq : (box27679_9_gram98_left.bind (run row27679Orientation.signs 32 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b49075baa387a0875296b084b54395715471b790b490927075baa897a397a097b08497419831b790b49032709740819384739843b543914390438043734170414031)) = box27679_9_gram99_run0 := by decide +kernel

private def box27679_9_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram99_run0.bind (run row27679Orientation.signs 30 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b490))).map Grid.toRows)
private def box27679_9_gram99_run32 : Option (Grid 12) := box27679_9_gram99_run32Rows.map Grid.ofRows
private theorem box27679_9_gram99_run32_eq : (box27679_9_gram99_run0.bind (run row27679Orientation.signs 30 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b490)) = box27679_9_gram99_run32 := by decide +kernel

private theorem box27679_9_gram99_run : box27679_9_gram98_left.bind (run row27679Orientation.signs 62 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b49075baa387a0875296b084b54395715471b790b490927075baa897a397a097b08497419831b790b49032709740819384739843b543914390438043734170414031) = box27679_9_gram99_run32 :=
  run_from_eq row27679Orientation.signs 32 30 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b49075baa387a0875296b084b54395715471b790b490927075baa897a397a097b08497419831b790b49032709740819384739843b543914390438043734170414031 box27679_9_gram99_run0_eq (box27679_9_gram99_run32_eq)

private def box27679_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram99_run32 0 0 1 7 (-103841836091712) false).map Grid.toRows)
private def box27679_9_gram99_left : Option (Grid 12) := box27679_9_gram99_leftRows.map Grid.ofRows
private theorem box27679_9_gram99_left_eq : splitChild? row27679Orientation.signs box27679_9_gram99_run32 0 0 1 7 (-103841836091712) false = box27679_9_gram99_left := by decide +kernel

private def box27679_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_9_gram99_run32 0 0 1 7 (-103841836091712) true).map Grid.toRows)
private def box27679_9_gram99_right : Option (Grid 12) := box27679_9_gram99_rightRows.map Grid.ofRows
private theorem box27679_9_gram99_right_eq : splitChild? row27679Orientation.signs box27679_9_gram99_run32 0 0 1 7 (-103841836091712) true = box27679_9_gram99_right := by decide +kernel

private def box27679_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram99_left.bind (run row27679Orientation.signs 32 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b4909270327098409740b54075ba85a7a3976397a3875296a095b084b783a973847382732173a0738073b54376327532957154718271327197417341704150415431b790b490))).map Grid.toRows)
private def box27679_9_gram100_run0 : Option (Grid 12) := box27679_9_gram100_run0Rows.map Grid.ofRows
private theorem box27679_9_gram100_run0_eq : (box27679_9_gram99_left.bind (run row27679Orientation.signs 32 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b4909270327098409740b54075ba85a7a3976397a3875296a095b084b783a973847382732173a0738073b54376327532957154718271327197417341704150415431b790b490)) = box27679_9_gram100_run0 := by decide +kernel

private def box27679_9_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram100_run0.bind (run row27679Orientation.signs 32 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b49092703270))).map Grid.toRows)
private def box27679_9_gram100_run32 : Option (Grid 12) := box27679_9_gram100_run32Rows.map Grid.ofRows
private theorem box27679_9_gram100_run32_eq : (box27679_9_gram100_run0.bind (run row27679Orientation.signs 32 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b49092703270)) = box27679_9_gram100_run32 := by decide +kernel

private def box27679_9_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram100_run32.bind (run row27679Orientation.signs 6 0xb9a5a965b584a673a3527632))).map Grid.toRows)
private def box27679_9_gram100_run64 : Option (Grid 12) := box27679_9_gram100_run64Rows.map Grid.ofRows
private theorem box27679_9_gram100_run64_eq : (box27679_9_gram100_run32.bind (run row27679Orientation.signs 6 0xb9a5a965b584a673a3527632)) = box27679_9_gram100_run64 := by decide +kernel

private theorem box27679_9_gram100_run : box27679_9_gram99_left.bind (run row27679Orientation.signs 70 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b4909270327098409740b54075ba85a7a3976397a3875296a095b084b783a973847382732173a0738073b54376327532957154718271327197417341704150415431b790b490) = box27679_9_gram100_run64 :=
  run_from_eq row27679Orientation.signs 32 38 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b4909270327098409740b54075ba85a7a3976397a3875296a095b084b783a973847382732173a0738073b54376327532957154718271327197417341704150415431b790b490 box27679_9_gram100_run0_eq (run_from_eq row27679Orientation.signs 32 6 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b49092703270 box27679_9_gram100_run32_eq (box27679_9_gram100_run64_eq))

def box27679_9_gram100 : Tree 12 := .close 70 0xb9a5a965b584a673a352763295715471537152718521a9b0b49075bab5a785a76397a38775965296a895a09585b4b08475a382732173a07376329571547153418521a9b0b790b4909270327098409740b54075ba85a7a3976397a3875296a095b084b783a973847382732173a0738073b54376327532957154718271327197417341704150415431b790b490
private theorem box27679_9_gram100_checked : box27679_9_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box27679_9_gram100_run (by decide +kernel)

private def box27679_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram99_right.bind (run row27679Orientation.signs 32 0x92759765926575a35273a352753295715371527175bab5a7a38775965296a895b5842173763298719571857184715471b790b49092703270974075ba85a7a897a3976397b083a97381738073b543763275325471974173417041))).map Grid.toRows)
private def box27679_9_gram101_run0 : Option (Grid 12) := box27679_9_gram101_run0Rows.map Grid.ofRows
private theorem box27679_9_gram101_run0_eq : (box27679_9_gram99_right.bind (run row27679Orientation.signs 32 0x92759765926575a35273a352753295715371527175bab5a7a38775965296a895b5842173763298719571857184715471b790b49092703270974075ba85a7a897a3976397b083a97381738073b543763275325471974173417041)) = box27679_9_gram101_run0 := by decide +kernel

private def box27679_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram101_run0.bind (run row27679Orientation.signs 13 0x92759765926575a35273a352753295715371527175bab5a7a387))).map Grid.toRows)
private def box27679_9_gram101_run32 : Option (Grid 12) := box27679_9_gram101_run32Rows.map Grid.ofRows
private theorem box27679_9_gram101_run32_eq : (box27679_9_gram101_run0.bind (run row27679Orientation.signs 13 0x92759765926575a35273a352753295715371527175bab5a7a387)) = box27679_9_gram101_run32 := by decide +kernel

private theorem box27679_9_gram101_run : box27679_9_gram99_right.bind (run row27679Orientation.signs 45 0x92759765926575a35273a352753295715371527175bab5a7a38775965296a895b5842173763298719571857184715471b790b49092703270974075ba85a7a897a3976397b083a97381738073b543763275325471974173417041) = box27679_9_gram101_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x92759765926575a35273a352753295715371527175bab5a7a38775965296a895b5842173763298719571857184715471b790b49092703270974075ba85a7a897a3976397b083a97381738073b543763275325471974173417041 box27679_9_gram101_run0_eq (box27679_9_gram101_run32_eq)

def box27679_9_gram101 : Tree 12 := .close 45 0x92759765926575a35273a352753295715371527175bab5a7a38775965296a895b5842173763298719571857184715471b790b49092703270974075ba85a7a897a3976397b083a97381738073b543763275325471974173417041
private theorem box27679_9_gram101_checked : box27679_9_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram101_run (by decide +kernel)

def box27679_9_gram99 : Tree 12 := .split 62 0x75ba5296b0845273b5437532957154715341b790b49075ba5296b084b543753295715471b790b49075ba5296b084b5437532957154715431b790b49075baa387a0875296b084b54395715471b790b490927075baa897a397a097b08497419831b790b49032709740819384739843b543914390438043734170414031 1 7 (-103841836091712) box27679_9_gram100 box27679_9_gram101
private theorem box27679_9_gram99_checked : box27679_9_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram98_left = true :=
  Tree.checkToFrom_split_eq box27679_9_gram99_run box27679_9_gram99_left_eq box27679_9_gram99_right_eq box27679_9_gram100_checked box27679_9_gram101_checked

private def box27679_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram98_right.bind (run row27679Orientation.signs 32 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041b790b49075bab084b5435471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380437341704154314031))).map Grid.toRows)
private def box27679_9_gram102_run0 : Option (Grid 12) := box27679_9_gram102_run0Rows.map Grid.ofRows
private theorem box27679_9_gram102_run0_eq : (box27679_9_gram98_right.bind (run row27679Orientation.signs 32 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041b790b49075bab084b5435471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380437341704154314031)) = box27679_9_gram102_run0 := by decide +kernel

private def box27679_9_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram102_run0.bind (run row27679Orientation.signs 32 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041))).map Grid.toRows)
private def box27679_9_gram102_run32 : Option (Grid 12) := box27679_9_gram102_run32Rows.map Grid.ofRows
private theorem box27679_9_gram102_run32_eq : (box27679_9_gram102_run0.bind (run row27679Orientation.signs 32 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041)) = box27679_9_gram102_run32 := by decide +kernel

private def box27679_9_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_9_gram102_run32.bind (run row27679Orientation.signs 20 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490))).map Grid.toRows)
private def box27679_9_gram102_run64 : Option (Grid 12) := box27679_9_gram102_run64Rows.map Grid.ofRows
private theorem box27679_9_gram102_run64_eq : (box27679_9_gram102_run32.bind (run row27679Orientation.signs 20 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490)) = box27679_9_gram102_run64 := by decide +kernel

private theorem box27679_9_gram102_run : box27679_9_gram98_right.bind (run row27679Orientation.signs 84 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041b790b49075bab084b5435471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380437341704154314031) = box27679_9_gram102_run64 :=
  run_from_eq row27679Orientation.signs 32 52 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041b790b49075bab084b5435471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380437341704154314031 box27679_9_gram102_run0_eq (run_from_eq row27679Orientation.signs 32 20 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041 box27679_9_gram102_run32_eq (box27679_9_gram102_run64_eq))

def box27679_9_gram102 : Tree 12 := .close 84 0xb0a4b074a074a4b1a0b1b7a1b091a471a051a1b8b1a7b7a5b584a854a15275328571a4715471b490b19075bab5a785a75296a175b5845273753295718571547175ba85a75296b584957185715471b79075ba85a77532b54075ba5296b0845273b543957154715041b790b49075bab084b5435471b790b490927075baa897b084217397419831b790b49032709740b084b193819384739843b5439143904380437341704154314031
private theorem box27679_9_gram102_checked : box27679_9_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram98_right = true :=
  Tree.checkToFrom_close_eq box27679_9_gram102_run (by decide +kernel)

def box27679_9_gram98 : Tree 12 := .split 1 0x5471 3 4 (161739636158124) box27679_9_gram99 box27679_9_gram102
private theorem box27679_9_gram98_checked : box27679_9_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram92_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram98_run box27679_9_gram98_left_eq box27679_9_gram98_right_eq box27679_9_gram99_checked box27679_9_gram102_checked

def box27679_9_gram92 : Tree 12 := .split 7 0xb490b083b3849043804354314031 1 7 (-108578567222877) box27679_9_gram93 box27679_9_gram98
theorem box27679_9_gram92_checked : box27679_9_gram92.checkToFrom row27679Orientation.signs (fun _ => false) box27679_9_gram80_right = true :=
  Tree.checkToFrom_split_eq box27679_9_gram92_run box27679_9_gram92_left_eq box27679_9_gram92_right_eq box27679_9_gram93_checked box27679_9_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
