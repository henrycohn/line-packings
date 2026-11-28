module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box14.Bounds

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram91_left.bind (run row27689Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27689_14_gram92_run0 : Option (Grid 12) := box27689_14_gram92_run0Rows.map Grid.ofRows
private theorem box27689_14_gram92_run0_eq : (box27689_14_gram91_left.bind (run row27689Orientation.signs 1 0xb387)) = box27689_14_gram92_run0 := by decide +kernel

private theorem box27689_14_gram92_run : box27689_14_gram91_left.bind (run row27689Orientation.signs 1 0xb387) = box27689_14_gram92_run0 :=
  box27689_14_gram92_run0_eq

private def box27689_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram92_run0 0 0 1 7 (-50403822783732) false).map Grid.toRows)
private def box27689_14_gram92_left : Option (Grid 12) := box27689_14_gram92_leftRows.map Grid.ofRows
private theorem box27689_14_gram92_left_eq : splitChild? row27689Orientation.signs box27689_14_gram92_run0 0 0 1 7 (-50403822783732) false = box27689_14_gram92_left := by decide +kernel

private def box27689_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram92_run0 0 0 1 7 (-50403822783732) true).map Grid.toRows)
private def box27689_14_gram92_right : Option (Grid 12) := box27689_14_gram92_rightRows.map Grid.ofRows
private theorem box27689_14_gram92_right_eq : splitChild? row27689Orientation.signs box27689_14_gram92_run0 0 0 1 7 (-50403822783732) true = box27689_14_gram92_right := by decide +kernel

private def box27689_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram92_left.bind (run row27689Orientation.signs 5 0x75a1a471a18781738271))).map Grid.toRows)
private def box27689_14_gram93_run0 : Option (Grid 12) := box27689_14_gram93_run0Rows.map Grid.ofRows
private theorem box27689_14_gram93_run0_eq : (box27689_14_gram92_left.bind (run row27689Orientation.signs 5 0x75a1a471a18781738271)) = box27689_14_gram93_run0 := by decide +kernel

private theorem box27689_14_gram93_run : box27689_14_gram92_left.bind (run row27689Orientation.signs 5 0x75a1a471a18781738271) = box27689_14_gram93_run0 :=
  box27689_14_gram93_run0_eq

private def box27689_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram93_run0 0 0 3 7 (87908738490621) false).map Grid.toRows)
private def box27689_14_gram93_left : Option (Grid 12) := box27689_14_gram93_leftRows.map Grid.ofRows
private theorem box27689_14_gram93_left_eq : splitChild? row27689Orientation.signs box27689_14_gram93_run0 0 0 3 7 (87908738490621) false = box27689_14_gram93_left := by decide +kernel

private def box27689_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram93_run0 0 0 3 7 (87908738490621) true).map Grid.toRows)
private def box27689_14_gram93_right : Option (Grid 12) := box27689_14_gram93_rightRows.map Grid.ofRows
private theorem box27689_14_gram93_right_eq : splitChild? row27689Orientation.signs box27689_14_gram93_run0 0 0 3 7 (87908738490621) true = box27689_14_gram93_right := by decide +kernel

private def box27689_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram93_left.bind (run row27689Orientation.signs 6 0x75a3a05143a7a387a1878173))).map Grid.toRows)
private def box27689_14_gram94_run0 : Option (Grid 12) := box27689_14_gram94_run0Rows.map Grid.ofRows
private theorem box27689_14_gram94_run0_eq : (box27689_14_gram93_left.bind (run row27689Orientation.signs 6 0x75a3a05143a7a387a1878173)) = box27689_14_gram94_run0 := by decide +kernel

private theorem box27689_14_gram94_run : box27689_14_gram93_left.bind (run row27689Orientation.signs 6 0x75a3a05143a7a387a1878173) = box27689_14_gram94_run0 :=
  box27689_14_gram94_run0_eq

private def box27689_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram94_run0 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27689_14_gram94_left : Option (Grid 12) := box27689_14_gram94_leftRows.map Grid.ofRows
private theorem box27689_14_gram94_left_eq : splitChild? row27689Orientation.signs box27689_14_gram94_run0 0 0 1 7 (-61216553046243) false = box27689_14_gram94_left := by decide +kernel

private def box27689_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram94_run0 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27689_14_gram94_right : Option (Grid 12) := box27689_14_gram94_rightRows.map Grid.ofRows
private theorem box27689_14_gram94_right_eq : splitChild? row27689Orientation.signs box27689_14_gram94_run0 0 0 1 7 (-61216553046243) true = box27689_14_gram94_right := by decide +kernel

private def box27689_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram94_left.bind (run row27689Orientation.signs 28 0x762161757051762121806185618475a382738073857184715371705140313270648575a38573817350738671857154715371437182717031))).map Grid.toRows)
private def box27689_14_gram95_run0 : Option (Grid 12) := box27689_14_gram95_run0Rows.map Grid.ofRows
private theorem box27689_14_gram95_run0_eq : (box27689_14_gram94_left.bind (run row27689Orientation.signs 28 0x762161757051762121806185618475a382738073857184715371705140313270648575a38573817350738671857154715371437182717031)) = box27689_14_gram95_run0 := by decide +kernel

private theorem box27689_14_gram95_run : box27689_14_gram94_left.bind (run row27689Orientation.signs 28 0x762161757051762121806185618475a382738073857184715371705140313270648575a38573817350738671857154715371437182717031) = box27689_14_gram95_run0 :=
  box27689_14_gram95_run0_eq

private def box27689_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram95_run0 0 0 3 7 (82389616524626) false).map Grid.toRows)
private def box27689_14_gram95_left : Option (Grid 12) := box27689_14_gram95_leftRows.map Grid.ofRows
private theorem box27689_14_gram95_left_eq : splitChild? row27689Orientation.signs box27689_14_gram95_run0 0 0 3 7 (82389616524626) false = box27689_14_gram95_left := by decide +kernel

private def box27689_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram95_run0 0 0 3 7 (82389616524626) true).map Grid.toRows)
private def box27689_14_gram95_right : Option (Grid 12) := box27689_14_gram95_rightRows.map Grid.ofRows
private theorem box27689_14_gram95_right_eq : splitChild? row27689Orientation.signs box27689_14_gram95_run0 0 0 3 7 (82389616524626) true = box27689_14_gram95_right := by decide +kernel

private def box27689_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram95_left.bind (run row27689Orientation.signs 32 0xb781b741b490b186617575a3b193b0838073b372b07286b176b1b7815371b2617051862176212180b176617575a3b193827353714031762132a021803270b387a387617575a382738173a07380739143437170313270))).map Grid.toRows)
private def box27689_14_gram96_run0 : Option (Grid 12) := box27689_14_gram96_run0Rows.map Grid.ofRows
private theorem box27689_14_gram96_run0_eq : (box27689_14_gram95_left.bind (run row27689Orientation.signs 32 0xb781b741b490b186617575a3b193b0838073b372b07286b176b1b7815371b2617051862176212180b176617575a3b193827353714031762132a021803270b387a387617575a382738173a07380739143437170313270)) = box27689_14_gram96_run0 := by decide +kernel

private def box27689_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram96_run0.bind (run row27689Orientation.signs 11 0xb781b741b490b186617575a3b193b0838073b372b072))).map Grid.toRows)
private def box27689_14_gram96_run32 : Option (Grid 12) := box27689_14_gram96_run32Rows.map Grid.ofRows
private theorem box27689_14_gram96_run32_eq : (box27689_14_gram96_run0.bind (run row27689Orientation.signs 11 0xb781b741b490b186617575a3b193b0838073b372b072)) = box27689_14_gram96_run32 := by decide +kernel

private theorem box27689_14_gram96_run : box27689_14_gram95_left.bind (run row27689Orientation.signs 43 0xb781b741b490b186617575a3b193b0838073b372b07286b176b1b7815371b2617051862176212180b176617575a3b193827353714031762132a021803270b387a387617575a382738173a07380739143437170313270) = box27689_14_gram96_run32 :=
  run_from_eq row27689Orientation.signs 32 11 0xb781b741b490b186617575a3b193b0838073b372b07286b176b1b7815371b2617051862176212180b176617575a3b193827353714031762132a021803270b387a387617575a382738173a07380739143437170313270 box27689_14_gram96_run0_eq (box27689_14_gram96_run32_eq)

def box27689_14_gram96 : Tree 12 := .close 43 0xb781b741b490b186617575a3b193b0838073b372b07286b176b1b7815371b2617051862176212180b176617575a3b193827353714031762132a021803270b387a387617575a382738173a07380739143437170313270
private theorem box27689_14_gram96_checked : box27689_14_gram96.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram96_run (by decide +kernel)

private def box27689_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram95_right.bind (run row27689Orientation.signs 32 0x81b66175b1949174b4939753b372b781b481b2815371b2618621762195b8b576b176617575a3b193b573857382738571847153717621218032709840b387a387617575a39873827381738073914353714371327170313270))).map Grid.toRows)
private def box27689_14_gram97_run0 : Option (Grid 12) := box27689_14_gram97_run0Rows.map Grid.ofRows
private theorem box27689_14_gram97_run0_eq : (box27689_14_gram95_right.bind (run row27689Orientation.signs 32 0x81b66175b1949174b4939753b372b781b481b2815371b2618621762195b8b576b176617575a3b193b573857382738571847153717621218032709840b387a387617575a39873827381738073914353714371327170313270)) = box27689_14_gram97_run0 := by decide +kernel

private def box27689_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram97_run0.bind (run row27689Orientation.signs 12 0x81b66175b1949174b4939753b372b781b481b2815371b261))).map Grid.toRows)
private def box27689_14_gram97_run32 : Option (Grid 12) := box27689_14_gram97_run32Rows.map Grid.ofRows
private theorem box27689_14_gram97_run32_eq : (box27689_14_gram97_run0.bind (run row27689Orientation.signs 12 0x81b66175b1949174b4939753b372b781b481b2815371b261)) = box27689_14_gram97_run32 := by decide +kernel

private theorem box27689_14_gram97_run : box27689_14_gram95_right.bind (run row27689Orientation.signs 44 0x81b66175b1949174b4939753b372b781b481b2815371b2618621762195b8b576b176617575a3b193b573857382738571847153717621218032709840b387a387617575a39873827381738073914353714371327170313270) = box27689_14_gram97_run32 :=
  run_from_eq row27689Orientation.signs 32 12 0x81b66175b1949174b4939753b372b781b481b2815371b2618621762195b8b576b176617575a3b193b573857382738571847153717621218032709840b387a387617575a39873827381738073914353714371327170313270 box27689_14_gram97_run0_eq (box27689_14_gram97_run32_eq)

def box27689_14_gram97 : Tree 12 := .close 44 0x81b66175b1949174b4939753b372b781b481b2815371b2618621762195b8b576b176617575a3b193b573857382738571847153717621218032709840b387a387617575a39873827381738073914353714371327170313270
private theorem box27689_14_gram97_checked : box27689_14_gram97.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram97_run (by decide +kernel)

def box27689_14_gram95 : Tree 12 := .split 28 0x762161757051762121806185618475a382738073857184715371705140313270648575a38573817350738671857154715371437182717031 3 7 (82389616524626) box27689_14_gram96 box27689_14_gram97
private theorem box27689_14_gram95_checked : box27689_14_gram95.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram95_run box27689_14_gram95_left_eq box27689_14_gram95_right_eq box27689_14_gram96_checked box27689_14_gram97_checked

private def box27689_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram94_right.bind (run row27689Orientation.signs 11 0x527375a3537175a3537175a363723270637153717031))).map Grid.toRows)
private def box27689_14_gram98_run0 : Option (Grid 12) := box27689_14_gram98_run0Rows.map Grid.ofRows
private theorem box27689_14_gram98_run0_eq : (box27689_14_gram94_right.bind (run row27689Orientation.signs 11 0x527375a3537175a3537175a363723270637153717031)) = box27689_14_gram98_run0 := by decide +kernel

private theorem box27689_14_gram98_run : box27689_14_gram94_right.bind (run row27689Orientation.signs 11 0x527375a3537175a3537175a363723270637153717031) = box27689_14_gram98_run0 :=
  box27689_14_gram98_run0_eq

private def box27689_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram98_run0 0 0 3 7 (82389616524626) false).map Grid.toRows)
private def box27689_14_gram98_left : Option (Grid 12) := box27689_14_gram98_leftRows.map Grid.ofRows
private theorem box27689_14_gram98_left_eq : splitChild? row27689Orientation.signs box27689_14_gram98_run0 0 0 3 7 (82389616524626) false = box27689_14_gram98_left := by decide +kernel

private def box27689_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram98_run0 0 0 3 7 (82389616524626) true).map Grid.toRows)
private def box27689_14_gram98_right : Option (Grid 12) := box27689_14_gram98_rightRows.map Grid.ofRows
private theorem box27689_14_gram98_right_eq : splitChild? row27689Orientation.signs box27689_14_gram98_run0 0 0 3 7 (82389616524626) true = box27689_14_gram98_right := by decide +kernel

private def box27689_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram98_left.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281b3716371537186217621b176617575a353717621617575a3b193b08382732173763232a03270b387a38761a5a1738173a0738073914363525371437170313270))).map Grid.toRows)
private def box27689_14_gram99_run0 : Option (Grid 12) := box27689_14_gram99_run0Rows.map Grid.ofRows
private theorem box27689_14_gram99_run0_eq : (box27689_14_gram98_left.bind (run row27689Orientation.signs 32 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281b3716371537186217621b176617575a353717621617575a3b193b08382732173763232a03270b387a38761a5a1738173a0738073914363525371437170313270)) = box27689_14_gram99_run0 := by decide +kernel

private def box27689_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram99_run0.bind (run row27689Orientation.signs 26 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281))).map Grid.toRows)
private def box27689_14_gram99_run32 : Option (Grid 12) := box27689_14_gram99_run32Rows.map Grid.ofRows
private theorem box27689_14_gram99_run32_eq : (box27689_14_gram99_run0.bind (run row27689Orientation.signs 26 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281)) = box27689_14_gram99_run32 := by decide +kernel

private theorem box27689_14_gram99_run : box27689_14_gram98_left.bind (run row27689Orientation.signs 58 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281b3716371537186217621b176617575a353717621617575a3b193b08382732173763232a03270b387a38761a5a1738173a0738073914363525371437170313270) = box27689_14_gram99_run32 :=
  run_from_eq row27689Orientation.signs 32 26 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281b3716371537186217621b176617575a353717621617575a3b193b08382732173763232a03270b387a38761a5a1738173a0738073914363525371437170313270 box27689_14_gram99_run0_eq (box27689_14_gram99_run32_eq)

def box27689_14_gram99 : Tree 12 := .close 58 0xb072b76276b1b781b281b261826121b0b1766175b193b372b072763286b176b1b781b26163b8b186b176617575a3b19386b1b281b3716371537186217621b176617575a353717621617575a3b193b08382732173763232a03270b387a38761a5a1738173a0738073914363525371437170313270
private theorem box27689_14_gram99_checked : box27689_14_gram99.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram99_run (by decide +kernel)

private def box27689_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram98_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b261b490b186617575a3b193b083b07286b1b781b3715371b26186217621b17661757621617575a38273b17361527632403121803270b387a387b175b573827381738073914363526371537143717031))).map Grid.toRows)
private def box27689_14_gram100_run0 : Option (Grid 12) := box27689_14_gram100_run0Rows.map Grid.ofRows
private theorem box27689_14_gram100_run0_eq : (box27689_14_gram98_right.bind (run row27689Orientation.signs 32 0xb084807370b2b072b781b261b490b186617575a3b193b083b07286b1b781b3715371b26186217621b17661757621617575a38273b17361527632403121803270b387a387b175b573827381738073914363526371537143717031)) = box27689_14_gram100_run0 := by decide +kernel

private def box27689_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram100_run0.bind (run row27689Orientation.signs 13 0xb084807370b2b072b781b261b490b186617575a3b193b083b072))).map Grid.toRows)
private def box27689_14_gram100_run32 : Option (Grid 12) := box27689_14_gram100_run32Rows.map Grid.ofRows
private theorem box27689_14_gram100_run32_eq : (box27689_14_gram100_run0.bind (run row27689Orientation.signs 13 0xb084807370b2b072b781b261b490b186617575a3b193b083b072)) = box27689_14_gram100_run32 := by decide +kernel

private theorem box27689_14_gram100_run : box27689_14_gram98_right.bind (run row27689Orientation.signs 45 0xb084807370b2b072b781b261b490b186617575a3b193b083b07286b1b781b3715371b26186217621b17661757621617575a38273b17361527632403121803270b387a387b175b573827381738073914363526371537143717031) = box27689_14_gram100_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0xb084807370b2b072b781b261b490b186617575a3b193b083b07286b1b781b3715371b26186217621b17661757621617575a38273b17361527632403121803270b387a387b175b573827381738073914363526371537143717031 box27689_14_gram100_run0_eq (box27689_14_gram100_run32_eq)

def box27689_14_gram100 : Tree 12 := .close 45 0xb084807370b2b072b781b261b490b186617575a3b193b083b07286b1b781b3715371b26186217621b17661757621617575a38273b17361527632403121803270b387a387b175b573827381738073914363526371537143717031
private theorem box27689_14_gram100_checked : box27689_14_gram100.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram100_run (by decide +kernel)

def box27689_14_gram98 : Tree 12 := .split 11 0x527375a3537175a3537175a363723270637153717031 3 7 (82389616524626) box27689_14_gram99 box27689_14_gram100
private theorem box27689_14_gram98_checked : box27689_14_gram98.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram98_run box27689_14_gram98_left_eq box27689_14_gram98_right_eq box27689_14_gram99_checked box27689_14_gram100_checked

def box27689_14_gram94 : Tree 12 := .split 6 0x75a3a05143a7a387a1878173 1 7 (-61216553046243) box27689_14_gram95 box27689_14_gram98
private theorem box27689_14_gram94_checked : box27689_14_gram94.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram94_run box27689_14_gram94_left_eq box27689_14_gram94_right_eq box27689_14_gram95_checked box27689_14_gram98_checked

private def box27689_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram93_right.bind (run row27689Orientation.signs 16 0x75a3537143515031327075a35471537175a3537175a3a3878173507332717031))).map Grid.toRows)
private def box27689_14_gram101_run0 : Option (Grid 12) := box27689_14_gram101_run0Rows.map Grid.ofRows
private theorem box27689_14_gram101_run0_eq : (box27689_14_gram93_right.bind (run row27689Orientation.signs 16 0x75a3537143515031327075a35471537175a3537175a3a3878173507332717031)) = box27689_14_gram101_run0 := by decide +kernel

private theorem box27689_14_gram101_run : box27689_14_gram93_right.bind (run row27689Orientation.signs 16 0x75a3537143515031327075a35471537175a3537175a3a3878173507332717031) = box27689_14_gram101_run0 :=
  box27689_14_gram101_run0_eq

private def box27689_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram101_run0 0 0 1 7 (-61216553046243) false).map Grid.toRows)
private def box27689_14_gram101_left : Option (Grid 12) := box27689_14_gram101_leftRows.map Grid.ofRows
private theorem box27689_14_gram101_left_eq : splitChild? row27689Orientation.signs box27689_14_gram101_run0 0 0 1 7 (-61216553046243) false = box27689_14_gram101_left := by decide +kernel

private def box27689_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram101_run0 0 0 1 7 (-61216553046243) true).map Grid.toRows)
private def box27689_14_gram101_right : Option (Grid 12) := box27689_14_gram101_rightRows.map Grid.ofRows
private theorem box27689_14_gram101_right_eq : splitChild? row27689Orientation.signs box27689_14_gram101_run0 0 0 1 7 (-61216553046243) true = box27689_14_gram101_right := by decide +kernel

private def box27689_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram101_left.bind (run row27689Orientation.signs 32 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387b375617575a3b57382738471547153717351705154315031403176212180327061a5a68575a38573827381738073a15385715371437182713271705175317031))).map Grid.toRows)
private def box27689_14_gram102_run0 : Option (Grid 12) := box27689_14_gram102_run0Rows.map Grid.ofRows
private theorem box27689_14_gram102_run0_eq : (box27689_14_gram101_left.bind (run row27689Orientation.signs 32 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387b375617575a3b57382738471547153717351705154315031403176212180327061a5a68575a38573827381738073a15385715371437182713271705175317031)) = box27689_14_gram102_run0 := by decide +kernel

private def box27689_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram102_run0.bind (run row27689Orientation.signs 32 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387))).map Grid.toRows)
private def box27689_14_gram102_run32 : Option (Grid 12) := box27689_14_gram102_run32Rows.map Grid.ofRows
private theorem box27689_14_gram102_run32_eq : (box27689_14_gram102_run0.bind (run row27689Orientation.signs 32 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387)) = box27689_14_gram102_run32 := by decide +kernel

private def box27689_14_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram102_run32.bind (run row27689Orientation.signs 17 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371))).map Grid.toRows)
private def box27689_14_gram102_run64 : Option (Grid 12) := box27689_14_gram102_run64Rows.map Grid.ofRows
private theorem box27689_14_gram102_run64_eq : (box27689_14_gram102_run32.bind (run row27689Orientation.signs 17 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371)) = box27689_14_gram102_run64 := by decide +kernel

private theorem box27689_14_gram102_run : box27689_14_gram101_left.bind (run row27689Orientation.signs 81 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387b375617575a3b57382738471547153717351705154315031403176212180327061a5a68575a38573827381738073a15385715371437182713271705175317031) = box27689_14_gram102_run64 :=
  run_from_eq row27689Orientation.signs 32 49 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387b375617575a3b57382738471547153717351705154315031403176212180327061a5a68575a38573827381738073a15385715371437182713271705175317031 box27689_14_gram102_run0_eq (run_from_eq row27689Orientation.signs 32 17 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387 box27689_14_gram102_run32_eq (box27689_14_gram102_run64_eq))

def box27689_14_gram102 : Tree 12 := .close 81 0xb18781b6b186b7956175975475a3b593b19395439143b37286b1b781b28154715371b26173514351862176212180327095b8a387b576b176617575a3b19398738573827381738073805391438571547153717351435170517621218032709840a387b375617575a3b57382738471547153717351705154315031403176212180327061a5a68575a38573827381738073a15385715371437182713271705175317031
private theorem box27689_14_gram102_checked : box27689_14_gram102.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram102_run (by decide +kernel)

private def box27689_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram101_right.bind (run row27689Orientation.signs 32 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621b576b1766175b173762121803270b375b1756175618475a3b5738273807384715371705140313270648575a38573817391438671857154715371437170517031))).map Grid.toRows)
private def box27689_14_gram103_run0 : Option (Grid 12) := box27689_14_gram103_run0Rows.map Grid.ofRows
private theorem box27689_14_gram103_run0_eq : (box27689_14_gram101_right.bind (run row27689Orientation.signs 32 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621b576b1766175b173762121803270b375b1756175618475a3b5738273807384715371705140313270648575a38573817391438671857154715371437170517031)) = box27689_14_gram103_run0 := by decide +kernel

private def box27689_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram103_run0.bind (run row27689Orientation.signs 32 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621))).map Grid.toRows)
private def box27689_14_gram103_run32 : Option (Grid 12) := box27689_14_gram103_run32Rows.map Grid.ofRows
private theorem box27689_14_gram103_run32_eq : (box27689_14_gram103_run0.bind (run row27689Orientation.signs 32 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621)) = box27689_14_gram103_run32 := by decide +kernel

private def box27689_14_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram103_run32.bind (run row27689Orientation.signs 32 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073))).map Grid.toRows)
private def box27689_14_gram103_run64 : Option (Grid 12) := box27689_14_gram103_run64Rows.map Grid.ofRows
private theorem box27689_14_gram103_run64_eq : (box27689_14_gram103_run32.bind (run row27689Orientation.signs 32 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073)) = box27689_14_gram103_run64 := by decide +kernel

private def box27689_14_gram103_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram103_run64.bind (run row27689Orientation.signs 2 0xb2818271))).map Grid.toRows)
private def box27689_14_gram103_run96 : Option (Grid 12) := box27689_14_gram103_run96Rows.map Grid.ofRows
private theorem box27689_14_gram103_run96_eq : (box27689_14_gram103_run64.bind (run row27689Orientation.signs 2 0xb2818271)) = box27689_14_gram103_run96 := by decide +kernel

private theorem box27689_14_gram103_run : box27689_14_gram101_right.bind (run row27689Orientation.signs 98 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621b576b1766175b173762121803270b375b1756175618475a3b5738273807384715371705140313270648575a38573817391438671857154715371437170517031) = box27689_14_gram103_run96 :=
  run_from_eq row27689Orientation.signs 32 66 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621b576b1766175b173762121803270b375b1756175618475a3b5738273807384715371705140313270648575a38573817391438671857154715371437170517031 box27689_14_gram103_run0_eq (run_from_eq row27689Orientation.signs 32 34 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621 box27689_14_gram103_run32_eq (run_from_eq row27689Orientation.signs 32 2 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073 box27689_14_gram103_run64_eq (box27689_14_gram103_run96_eq)))

def box27689_14_gram103 : Tree 12 := .close 98 0xb2818271b261826121b0b27061b721b7b175617586b4b584b084b174b07276b184b1b781b481b26170517621b490218064b7b5766485b1756175b184b08475a382738073b07286b1b7815371b261b4903270b576b1766175b193b083b072b781b261705176212180b176b375617575a3b5738273b1738073b7818571b371537170517621b576b1766175b173762121803270b375b1756175618475a3b5738273807384715371705140313270648575a38573817391438671857154715371437170517031
private theorem box27689_14_gram103_checked : box27689_14_gram103.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram103_run (by decide +kernel)

def box27689_14_gram101 : Tree 12 := .split 16 0x75a3537143515031327075a35471537175a3537175a3a3878173507332717031 1 7 (-61216553046243) box27689_14_gram102 box27689_14_gram103
private theorem box27689_14_gram101_checked : box27689_14_gram101.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram101_run box27689_14_gram101_left_eq box27689_14_gram101_right_eq box27689_14_gram102_checked box27689_14_gram103_checked

def box27689_14_gram93 : Tree 12 := .split 5 0x75a1a471a18781738271 3 7 (87908738490621) box27689_14_gram94 box27689_14_gram101
private theorem box27689_14_gram93_checked : box27689_14_gram93.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram93_run box27689_14_gram93_left_eq box27689_14_gram93_right_eq box27689_14_gram94_checked box27689_14_gram101_checked

private def box27689_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram92_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031))).map Grid.toRows)
private def box27689_14_gram104_run0 : Option (Grid 12) := box27689_14_gram104_run0Rows.map Grid.ofRows
private theorem box27689_14_gram104_run0_eq : (box27689_14_gram92_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031)) = box27689_14_gram104_run0 := by decide +kernel

private theorem box27689_14_gram104_run : box27689_14_gram92_right.bind (run row27689Orientation.signs 6 0xa087b174b193914343717031) = box27689_14_gram104_run0 :=
  box27689_14_gram104_run0_eq

private def box27689_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram104_run0 0 0 3 7 (87908738490621) false).map Grid.toRows)
private def box27689_14_gram104_left : Option (Grid 12) := box27689_14_gram104_leftRows.map Grid.ofRows
private theorem box27689_14_gram104_left_eq : splitChild? row27689Orientation.signs box27689_14_gram104_run0 0 0 3 7 (87908738490621) false = box27689_14_gram104_left := by decide +kernel

private def box27689_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram104_run0 0 0 3 7 (87908738490621) true).map Grid.toRows)
private def box27689_14_gram104_right : Option (Grid 12) := box27689_14_gram104_rightRows.map Grid.ofRows
private theorem box27689_14_gram104_right_eq : splitChild? row27689Orientation.signs box27689_14_gram104_run0 0 0 3 7 (87908738490621) true = box27689_14_gram104_right := by decide +kernel

private def box27689_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram104_left.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
private def box27689_14_gram105_run0 : Option (Grid 12) := box27689_14_gram105_run0Rows.map Grid.ofRows
private theorem box27689_14_gram105_run0_eq : (box27689_14_gram104_left.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_14_gram105_run0 := by decide +kernel

private theorem box27689_14_gram105_run : box27689_14_gram104_left.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_14_gram105_run0 :=
  box27689_14_gram105_run0_eq

private def box27689_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram105_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram105_left : Option (Grid 12) := box27689_14_gram105_leftRows.map Grid.ofRows
private theorem box27689_14_gram105_left_eq : splitChild? row27689Orientation.signs box27689_14_gram105_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram105_left := by decide +kernel

private def box27689_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram105_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram105_right : Option (Grid 12) := box27689_14_gram105_rightRows.map Grid.ofRows
private theorem box27689_14_gram105_right_eq : splitChild? row27689Orientation.signs box27689_14_gram105_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram105_right := by decide +kernel

private def box27689_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram105_left.bind (run row27689Orientation.signs 27 0xb1766175b173b3717621617576216175762161757621617575a321735371327075a353717051503161a5a18775a38173507353717031))).map Grid.toRows)
private def box27689_14_gram106_run0 : Option (Grid 12) := box27689_14_gram106_run0Rows.map Grid.ofRows
private theorem box27689_14_gram106_run0_eq : (box27689_14_gram105_left.bind (run row27689Orientation.signs 27 0xb1766175b173b3717621617576216175762161757621617575a321735371327075a353717051503161a5a18775a38173507353717031)) = box27689_14_gram106_run0 := by decide +kernel

private theorem box27689_14_gram106_run : box27689_14_gram105_left.bind (run row27689Orientation.signs 27 0xb1766175b173b3717621617576216175762161757621617575a321735371327075a353717051503161a5a18775a38173507353717031) = box27689_14_gram106_run0 :=
  box27689_14_gram106_run0_eq

private def box27689_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram106_run0 0 0 3 7 (82389616524626) false).map Grid.toRows)
private def box27689_14_gram106_left : Option (Grid 12) := box27689_14_gram106_leftRows.map Grid.ofRows
private theorem box27689_14_gram106_left_eq : splitChild? row27689Orientation.signs box27689_14_gram106_run0 0 0 3 7 (82389616524626) false = box27689_14_gram106_left := by decide +kernel

private def box27689_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram106_run0 0 0 3 7 (82389616524626) true).map Grid.toRows)
private def box27689_14_gram106_right : Option (Grid 12) := box27689_14_gram106_rightRows.map Grid.ofRows
private theorem box27689_14_gram106_right_eq : splitChild? row27689Orientation.signs box27689_14_gram106_run0 0 0 3 7 (82389616524626) true = box27689_14_gram106_right := by decide +kernel

private def box27689_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram106_left.bind (run row27689Orientation.signs 32 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573a2738273b1732173a073807386b176b1b781b3715371705150318621762132a0b2a8a387b176617575a3ba73a2738273b17381732173a073b371537170313270))).map Grid.toRows)
private def box27689_14_gram107_run0 : Option (Grid 12) := box27689_14_gram107_run0Rows.map Grid.ofRows
private theorem box27689_14_gram107_run0_eq : (box27689_14_gram106_left.bind (run row27689Orientation.signs 32 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573a2738273b1732173a073807386b176b1b781b3715371705150318621762132a0b2a8a387b176617575a3ba73a2738273b17381732173a073b371537170313270)) = box27689_14_gram107_run0 := by decide +kernel

private def box27689_14_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram107_run0.bind (run row27689Orientation.signs 30 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573))).map Grid.toRows)
private def box27689_14_gram107_run32 : Option (Grid 12) := box27689_14_gram107_run32Rows.map Grid.ofRows
private theorem box27689_14_gram107_run32_eq : (box27689_14_gram107_run0.bind (run row27689Orientation.signs 30 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573)) = box27689_14_gram107_run32 := by decide +kernel

private theorem box27689_14_gram107_run : box27689_14_gram106_left.bind (run row27689Orientation.signs 62 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573a2738273b1732173a073807386b176b1b781b3715371705150318621762132a0b2a8a387b176617575a3ba73a2738273b17381732173a073b371537170313270) = box27689_14_gram107_run32 :=
  run_from_eq row27689Orientation.signs 32 30 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573a2738273b1732173a073807386b176b1b781b3715371705150318621762132a0b2a8a387b176617575a3ba73a2738273b17381732173a073b371537170313270 box27689_14_gram107_run0_eq (box27689_14_gram107_run32_eq)

def box27689_14_gram107 : Tree 12 := .close 62 0xb07676b5b76575a3b083b573807370b2b3726072b5627652763276b1b781b28163715371b261826132a063b852b6b576b176617575a352a3b083b573a2738273b1732173a073807386b176b1b781b3715371705150318621762132a0b2a8a387b176617575a3ba73a2738273b17381732173a073b371537170313270
private theorem box27689_14_gram107_checked : box27689_14_gram107.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram107_run (by decide +kernel)

private def box27689_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram106_right.bind (run row27689Orientation.signs 32 0xb076b765b083b573807370b2b3726072765276b1b781b261762152b6b576b176617575a352a3b083b573b1732173b781762132a0b2a8a387b176617575a3ba73a273827381732173a0738073b371537170313270))).map Grid.toRows)
private def box27689_14_gram108_run0 : Option (Grid 12) := box27689_14_gram108_run0Rows.map Grid.ofRows
private theorem box27689_14_gram108_run0_eq : (box27689_14_gram106_right.bind (run row27689Orientation.signs 32 0xb076b765b083b573807370b2b3726072765276b1b781b261762152b6b576b176617575a352a3b083b573b1732173b781762132a0b2a8a387b176617575a3ba73a273827381732173a0738073b371537170313270)) = box27689_14_gram108_run0 := by decide +kernel

private def box27689_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram108_run0.bind (run row27689Orientation.signs 10 0xb076b765b083b573807370b2b3726072765276b1))).map Grid.toRows)
private def box27689_14_gram108_run32 : Option (Grid 12) := box27689_14_gram108_run32Rows.map Grid.ofRows
private theorem box27689_14_gram108_run32_eq : (box27689_14_gram108_run0.bind (run row27689Orientation.signs 10 0xb076b765b083b573807370b2b3726072765276b1)) = box27689_14_gram108_run32 := by decide +kernel

private theorem box27689_14_gram108_run : box27689_14_gram106_right.bind (run row27689Orientation.signs 42 0xb076b765b083b573807370b2b3726072765276b1b781b261762152b6b576b176617575a352a3b083b573b1732173b781762132a0b2a8a387b176617575a3ba73a273827381732173a0738073b371537170313270) = box27689_14_gram108_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0xb076b765b083b573807370b2b3726072765276b1b781b261762152b6b576b176617575a352a3b083b573b1732173b781762132a0b2a8a387b176617575a3ba73a273827381732173a0738073b371537170313270 box27689_14_gram108_run0_eq (box27689_14_gram108_run32_eq)

def box27689_14_gram108 : Tree 12 := .close 42 0xb076b765b083b573807370b2b3726072765276b1b781b261762152b6b576b176617575a352a3b083b573b1732173b781762132a0b2a8a387b176617575a3ba73a273827381732173a0738073b371537170313270
private theorem box27689_14_gram108_checked : box27689_14_gram108.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram108_run (by decide +kernel)

def box27689_14_gram106 : Tree 12 := .split 27 0xb1766175b173b3717621617576216175762161757621617575a321735371327075a353717051503161a5a18775a38173507353717031 3 7 (82389616524626) box27689_14_gram107 box27689_14_gram108
private theorem box27689_14_gram106_checked : box27689_14_gram106.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram106_run box27689_14_gram106_left_eq box27689_14_gram106_right_eq box27689_14_gram107_checked box27689_14_gram108_checked

private def box27689_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram105_right.bind (run row27689Orientation.signs 4 0x8174718381748173))).map Grid.toRows)
private def box27689_14_gram109_run0 : Option (Grid 12) := box27689_14_gram109_run0Rows.map Grid.ofRows
private theorem box27689_14_gram109_run0_eq : (box27689_14_gram105_right.bind (run row27689Orientation.signs 4 0x8174718381748173)) = box27689_14_gram109_run0 := by decide +kernel

private theorem box27689_14_gram109_run : box27689_14_gram105_right.bind (run row27689Orientation.signs 4 0x8174718381748173) = box27689_14_gram109_run0 :=
  box27689_14_gram109_run0_eq

def box27689_14_gram109 : Tree 12 := .close 4 0x8174718381748173
private theorem box27689_14_gram109_checked : box27689_14_gram109.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram109_run (by decide +kernel)

def box27689_14_gram105 : Tree 12 := .split 2 0x75a3a387 1 7 (-39591092521221) box27689_14_gram106 box27689_14_gram109
private theorem box27689_14_gram105_checked : box27689_14_gram105.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram105_run box27689_14_gram105_left_eq box27689_14_gram105_right_eq box27689_14_gram106_checked box27689_14_gram109_checked

private def box27689_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram104_right.bind (run row27689Orientation.signs 8 0x43a78273a4713270a387a18780737031))).map Grid.toRows)
private def box27689_14_gram110_run0 : Option (Grid 12) := box27689_14_gram110_run0Rows.map Grid.ofRows
private theorem box27689_14_gram110_run0_eq : (box27689_14_gram104_right.bind (run row27689Orientation.signs 8 0x43a78273a4713270a387a18780737031)) = box27689_14_gram110_run0 := by decide +kernel

private theorem box27689_14_gram110_run : box27689_14_gram104_right.bind (run row27689Orientation.signs 8 0x43a78273a4713270a387a18780737031) = box27689_14_gram110_run0 :=
  box27689_14_gram110_run0_eq

private def box27689_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram110_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27689_14_gram110_left : Option (Grid 12) := box27689_14_gram110_leftRows.map Grid.ofRows
private theorem box27689_14_gram110_left_eq : splitChild? row27689Orientation.signs box27689_14_gram110_run0 0 0 1 7 (-39591092521221) false = box27689_14_gram110_left := by decide +kernel

private def box27689_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram110_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27689_14_gram110_right : Option (Grid 12) := box27689_14_gram110_rightRows.map Grid.ofRows
private theorem box27689_14_gram110_right_eq : splitChild? row27689Orientation.signs box27689_14_gram110_run0 0 0 1 7 (-39591092521221) true = box27689_14_gram110_right := by decide +kernel

private def box27689_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram110_left.bind (run row27689Orientation.signs 32 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621b1766175b083b173b781b3717621b176617575a3b17353717621617575a353717621617575a3537161a5b38475a3847140312180a18781738073437182717031))).map Grid.toRows)
private def box27689_14_gram111_run0 : Option (Grid 12) := box27689_14_gram111_run0Rows.map Grid.ofRows
private theorem box27689_14_gram111_run0_eq : (box27689_14_gram110_left.bind (run row27689Orientation.signs 32 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621b1766175b083b173b781b3717621b176617575a3b17353717621617575a353717621617575a3537161a5b38475a3847140312180a18781738073437182717031)) = box27689_14_gram111_run0 := by decide +kernel

private def box27689_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram111_run0.bind (run row27689Orientation.signs 32 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621))).map Grid.toRows)
private def box27689_14_gram111_run32 : Option (Grid 12) := box27689_14_gram111_run32Rows.map Grid.ofRows
private theorem box27689_14_gram111_run32_eq : (box27689_14_gram111_run0.bind (run row27689Orientation.signs 32 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621)) = box27689_14_gram111_run32 := by decide +kernel

private def box27689_14_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram111_run32.bind (run row27689Orientation.signs 18 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261))).map Grid.toRows)
private def box27689_14_gram111_run64 : Option (Grid 12) := box27689_14_gram111_run64Rows.map Grid.ofRows
private theorem box27689_14_gram111_run64_eq : (box27689_14_gram111_run32.bind (run row27689Orientation.signs 18 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261)) = box27689_14_gram111_run64 := by decide +kernel

private theorem box27689_14_gram111_run : box27689_14_gram110_left.bind (run row27689Orientation.signs 82 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621b1766175b083b173b781b3717621b176617575a3b17353717621617575a353717621617575a3537161a5b38475a3847140312180a18781738073437182717031) = box27689_14_gram111_run64 :=
  run_from_eq row27689Orientation.signs 32 50 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621b1766175b083b173b781b3717621b176617575a3b17353717621617575a353717621617575a3537161a5b38475a3847140312180a18781738073437182717031 box27689_14_gram111_run0_eq (run_from_eq row27689Orientation.signs 32 18 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621 box27689_14_gram111_run32_eq (box27689_14_gram111_run64_eq))

def box27689_14_gram111 : Tree 12 := .close 82 0x762176b061b021b0b16061b721b770b6b17560b4b184b084b064607276b1b781b571b261b49064b7b576b1756175b184b07276b1b7816481b2617621b490b576b175b18475a3b07286b1b781b5715371b2618621b490b576b1766175b072b781b2617621b1766175b083b173b781b3717621b176617575a3b17353717621617575a353717621617575a3537161a5b38475a3847140312180a18781738073437182717031
private theorem box27689_14_gram111_checked : box27689_14_gram111.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box27689_14_gram111_run (by decide +kernel)

private def box27689_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram110_right.bind (run row27689Orientation.signs 5 0x80318174817380434371))).map Grid.toRows)
private def box27689_14_gram112_run0 : Option (Grid 12) := box27689_14_gram112_run0Rows.map Grid.ofRows
private theorem box27689_14_gram112_run0_eq : (box27689_14_gram110_right.bind (run row27689Orientation.signs 5 0x80318174817380434371)) = box27689_14_gram112_run0 := by decide +kernel

private theorem box27689_14_gram112_run : box27689_14_gram110_right.bind (run row27689Orientation.signs 5 0x80318174817380434371) = box27689_14_gram112_run0 :=
  box27689_14_gram112_run0_eq

def box27689_14_gram112 : Tree 12 := .close 5 0x80318174817380434371
private theorem box27689_14_gram112_checked : box27689_14_gram112.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box27689_14_gram112_run (by decide +kernel)

def box27689_14_gram110 : Tree 12 := .split 8 0x43a78273a4713270a387a18780737031 1 7 (-39591092521221) box27689_14_gram111 box27689_14_gram112
private theorem box27689_14_gram110_checked : box27689_14_gram110.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram104_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram110_run box27689_14_gram110_left_eq box27689_14_gram110_right_eq box27689_14_gram111_checked box27689_14_gram112_checked

def box27689_14_gram104 : Tree 12 := .split 6 0xa087b174b193914343717031 3 7 (87908738490621) box27689_14_gram105 box27689_14_gram110
private theorem box27689_14_gram104_checked : box27689_14_gram104.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box27689_14_gram104_run box27689_14_gram104_left_eq box27689_14_gram104_right_eq box27689_14_gram105_checked box27689_14_gram110_checked

def box27689_14_gram92 : Tree 12 := .split 1 0xb387 1 7 (-50403822783732) box27689_14_gram93 box27689_14_gram104
theorem box27689_14_gram92_checked : box27689_14_gram92.checkToFrom row27689Orientation.signs (fun _ => false) box27689_14_gram91_left = true :=
  Tree.checkToFrom_split_eq box27689_14_gram92_run box27689_14_gram92_left_eq box27689_14_gram92_right_eq box27689_14_gram93_checked box27689_14_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
